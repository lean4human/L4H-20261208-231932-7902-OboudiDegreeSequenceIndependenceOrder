import Target

/-!
Counterexample to Oboudi's Question 1 as fixed in `Target.lean`.

Two trees on eight vertices:

* `treeG` has edges 0-1, 0-2, 1-4, 1-6, 1-7, 2-3, 4-5 and sorted degree
  sequence (4, 2, 2, 2, 1, 1, 1, 1);
* `treeH` has edges 0-1, 0-2, 0-3, 1-4, 1-7, 4-5, 4-6 and sorted degree
  sequence (3, 3, 3, 1, 1, 1, 1, 1).

The degree sequence of `treeG` is lexicographically greater (first entries
4 > 3). Both trees have the independence polynomial
1 + 8x + 21x^2 + 23x^3 + 11x^4 + 2x^5. The target's strict order
`GraphGreater` requires the two independence polynomials to differ, so it
fails for this pair.

The independent-set counts, degrees and edge counts are computed by kernel
reduction (`decide +kernel`); no `native_decide` is used.
-/

open Finset SimpleGraph

namespace OboudiCounterexample

/-- Edge list of the first tree. -/
def edgesG : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 4), (1, 6), (1, 7), (2, 3), (4, 5)]

/-- Edge list of the second tree. -/
def edgesH : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 7), (4, 5), (4, 6)]

/-- The tree with degree sequence (4, 2, 2, 2, 1, 1, 1, 1). -/
abbrev treeG : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ edgesG

/-- The tree with degree sequence (3, 3, 3, 1, 1, 1, 1, 1). -/
abbrev treeH : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ edgesH

/-- Computable adjacency test for `treeG`; any instance in the target equals it. -/
abbrev decG : DecidableRel treeG.Adj := inferInstance

/-- Computable adjacency test for `treeH`. -/
abbrev decH : DecidableRel treeH.Adj := inferInstance

/-- The head of a list sorted in nonincreasing order is its maximum. -/
theorem head_aux (l L : List ℕ) (m : ℕ) (hp : L.Perm l)
    (hs : L.Pairwise fun a b => decide (b ≤ a) = true)
    (hm : m ∈ l) (hle : ∀ x ∈ l, x ≤ m) : L.getD 0 0 = m := by
  cases L with
  | nil =>
    have h := hp.symm.subset hm
    simp at h
  | cons a t =>
    have ha : a ∈ l := hp.subset (List.mem_cons.2 (Or.inl rfl))
    have hma : m ∈ a :: t := hp.symm.subset hm
    have hg : (a :: t).getD 0 0 = a := rfl
    rw [hg]
    rcases List.mem_cons.1 hma with h | h
    · exact h.symm
    · have h1 := List.rel_of_pairwise_cons hs h
      simp only [decide_eq_true_eq] at h1
      have h2 := hle a ha
      omega

/-- The first entry of the degree-sequence sort is the largest element. -/
theorem head_of_sorted (l : List ℕ) (m : ℕ) (hm : m ∈ l) (hle : ∀ x ∈ l, x ≤ m) :
    (l.mergeSort (fun a b => decide (b ≤ a))).getD 0 0 = m := by
  refine head_aux l _ m (List.mergeSort_perm l _) ?_ hm hle
  exact List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
    l

theorem degSeq_head_G (iG : DecidableRel treeG.Adj) :
    (@OboudiDegreeSequenceOrder.degreeSequence 8 treeG iG).getD 0 0 = 4 := by
  obtain rfl : iG = decG := Subsingleton.elim _ _
  unfold OboudiDegreeSequenceOrder.degreeSequence
  apply head_of_sorted
  · decide +kernel
  · decide +kernel

theorem degSeq_head_H (iH : DecidableRel treeH.Adj) :
    (@OboudiDegreeSequenceOrder.degreeSequence 8 treeH iH).getD 0 0 = 3 := by
  obtain rfl : iH = decH := Subsingleton.elim _ _
  unfold OboudiDegreeSequenceOrder.degreeSequence
  apply head_of_sorted
  · decide +kernel
  · decide +kernel

/-- The degree sequence of `treeG` is lexicographically greater than that of `treeH`. -/
theorem lexGH (iG : DecidableRel treeG.Adj) (iH : DecidableRel treeH.Adj) :
    @OboudiDegreeSequenceOrder.DegreeLexGreater 8 treeG treeH iG iH := by
  refine ⟨0, ?_, fun j hj => ?_⟩
  · show (@OboudiDegreeSequenceOrder.degreeSequence 8 treeH iH).getD 0 0 <
      (@OboudiDegreeSequenceOrder.degreeSequence 8 treeG iG).getD 0 0
    rw [degSeq_head_G iG, degSeq_head_H iH]
    norm_num
  · exact absurd hj (Fin.not_lt_zero j)

/-- Both trees have the same number of independent sets of every size. -/
theorem indep_card_eq :
    ∀ r, r < 9 → (treeG.indepSetFinset r).card = (treeH.indepSetFinset r).card := by
  decide +kernel

/-- The two trees have the same independence polynomial. -/
theorem indep_eq (iG : DecidableRel treeG.Adj) (iH : DecidableRel treeH.Adj) :
    @OboudiDegreeSequenceOrder.independencePolynomial 8 treeG iG =
      @OboudiDegreeSequenceOrder.independencePolynomial 8 treeH iH := by
  obtain rfl : iG = decG := Subsingleton.elim _ _
  obtain rfl : iH = decH := Subsingleton.elim _ _
  unfold OboudiDegreeSequenceOrder.independencePolynomial
  refine Finset.sum_congr rfl fun r hr => ?_
  have hc := indep_card_eq r (Finset.mem_range.1 hr)
  exact congrArg (fun m : ℕ => Polynomial.C (m : ℝ) * Polynomial.X ^ r) hc

theorem treeG_isTree : treeG.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have e01 : treeG.Adj 0 1 := by decide
    have e02 : treeG.Adj 0 2 := by decide
    have e14 : treeG.Adj 1 4 := by decide
    have e16 : treeG.Adj 1 6 := by decide
    have e17 : treeG.Adj 1 7 := by decide
    have e23 : treeG.Adj 2 3 := by decide
    have e45 : treeG.Adj 4 5 := by decide
    refine ⟨0, fun w => ?_⟩
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact e01.reachable
    · exact e02.reachable
    · exact e02.reachable.trans e23.reachable
    · exact e01.reachable.trans e14.reachable
    · exact (e01.reachable.trans e14.reachable).trans e45.reachable
    · exact e01.reachable.trans e16.reachable
    · exact e01.reachable.trans e17.reachable
  · have h : treeG.edgeFinset.card = 7 := by decide +kernel
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, h]

theorem treeH_isTree : treeH.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have e01 : treeH.Adj 0 1 := by decide
    have e02 : treeH.Adj 0 2 := by decide
    have e03 : treeH.Adj 0 3 := by decide
    have e14 : treeH.Adj 1 4 := by decide
    have e17 : treeH.Adj 1 7 := by decide
    have e45 : treeH.Adj 4 5 := by decide
    have e46 : treeH.Adj 4 6 := by decide
    refine ⟨0, fun w => ?_⟩
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact e01.reachable
    · exact e02.reachable
    · exact e03.reachable
    · exact e01.reachable.trans e14.reachable
    · exact (e01.reachable.trans e14.reachable).trans e45.reachable
    · exact (e01.reachable.trans e14.reachable).trans e46.reachable
    · exact e01.reachable.trans e17.reachable
  · have h : treeH.edgeFinset.card = 7 := by decide +kernel
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, h]

end OboudiCounterexample

open OboudiCounterexample in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h8 := h 8 (by norm_num) treeG treeH treeG_isTree treeH_isTree (lexGH _ _)
  obtain ⟨hne, -⟩ := h8
  exact hne (indep_eq _ _)
