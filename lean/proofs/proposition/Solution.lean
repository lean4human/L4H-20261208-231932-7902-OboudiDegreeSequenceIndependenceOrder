import Target

/-!
Counterexample to Oboudi's Question 1 as fixed in `Target.lean`.

Two trees on eight vertices:

* `oboudi_treeG` has edges 0-1, 0-2, 1-4, 1-6, 1-7, 2-3, 4-5 and sorted degree
  sequence (4, 2, 2, 2, 1, 1, 1, 1);
* `oboudi_treeH` has edges 0-1, 0-2, 0-3, 1-4, 1-7, 4-5, 4-6 and sorted degree
  sequence (3, 3, 3, 1, 1, 1, 1, 1).

The degree sequence of `oboudi_treeG` is lexicographically greater (first entries
4 > 3). Both trees have the independence polynomial
1 + 8x + 21x^2 + 23x^3 + 11x^4 + 2x^5. The target's strict order
`GraphGreater` requires the two independence polynomials to differ, so it
fails for this pair.

The independent-set counts, degrees and edge counts are computed by kernel
reduction (`decide +kernel`).
-/

open Finset SimpleGraph

/-- Edge list of the first tree. -/
def oboudi_edgesG : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 4), (1, 6), (1, 7), (2, 3), (4, 5)]

/-- Edge list of the second tree. -/
def oboudi_edgesH : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 7), (4, 5), (4, 6)]

/-- The tree with degree sequence (4, 2, 2, 2, 1, 1, 1, 1). -/
abbrev oboudi_treeG : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ oboudi_edgesG

/-- The tree with degree sequence (3, 3, 3, 1, 1, 1, 1, 1). -/
abbrev oboudi_treeH : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ oboudi_edgesH

/-- Computable adjacency test for `oboudi_treeG`; any instance in the target equals it. -/
abbrev oboudi_decG : DecidableRel oboudi_treeG.Adj := inferInstance

/-- Computable adjacency test for `oboudi_treeH`. -/
abbrev oboudi_decH : DecidableRel oboudi_treeH.Adj := inferInstance

/-- The head of a list sorted in nonincreasing order is its maximum. -/
theorem oboudi_head_aux (l L : List ℕ) (m : ℕ) (hp : L.Perm l)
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
theorem oboudi_head_of_sorted (l : List ℕ) (m : ℕ) (hm : m ∈ l) (hle : ∀ x ∈ l, x ≤ m) :
    (l.mergeSort (fun a b => decide (b ≤ a))).getD 0 0 = m := by
  refine oboudi_head_aux l _ m (List.mergeSort_perm l _) ?_ hm hle
  exact List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
    l

theorem oboudi_degSeq_head_G (iG : DecidableRel oboudi_treeG.Adj) :
    (@OboudiDegreeSequenceOrder.degreeSequence 8 oboudi_treeG iG).getD 0 0 = 4 := by
  obtain rfl : iG = oboudi_decG := Subsingleton.elim _ _
  unfold OboudiDegreeSequenceOrder.degreeSequence
  apply oboudi_head_of_sorted
  · decide +kernel
  · decide +kernel

theorem oboudi_degSeq_head_H (iH : DecidableRel oboudi_treeH.Adj) :
    (@OboudiDegreeSequenceOrder.degreeSequence 8 oboudi_treeH iH).getD 0 0 = 3 := by
  obtain rfl : iH = oboudi_decH := Subsingleton.elim _ _
  unfold OboudiDegreeSequenceOrder.degreeSequence
  apply oboudi_head_of_sorted
  · decide +kernel
  · decide +kernel

/-- The degree sequence of `oboudi_treeG` is lexicographically greater than that of `oboudi_treeH`. -/
theorem oboudi_lexGH (iG : DecidableRel oboudi_treeG.Adj) (iH : DecidableRel oboudi_treeH.Adj) :
    @OboudiDegreeSequenceOrder.DegreeLexGreater 8 oboudi_treeG oboudi_treeH iG iH := by
  refine ⟨0, ?_, fun j hj => ?_⟩
  · show (@OboudiDegreeSequenceOrder.degreeSequence 8 oboudi_treeH iH).getD 0 0 <
      (@OboudiDegreeSequenceOrder.degreeSequence 8 oboudi_treeG iG).getD 0 0
    rw [oboudi_degSeq_head_G iG, oboudi_degSeq_head_H iH]
    norm_num
  · exact absurd hj (Fin.not_lt_zero j)

/-- Both trees have the same number of independent sets of every size. -/
theorem oboudi_indep_card_eq :
    ∀ r, r < 9 → (oboudi_treeG.indepSetFinset r).card = (oboudi_treeH.indepSetFinset r).card := by
  decide +kernel

/-- The two trees have the same independence polynomial. -/
theorem oboudi_indep_eq (iG : DecidableRel oboudi_treeG.Adj) (iH : DecidableRel oboudi_treeH.Adj) :
    @OboudiDegreeSequenceOrder.independencePolynomial 8 oboudi_treeG iG =
      @OboudiDegreeSequenceOrder.independencePolynomial 8 oboudi_treeH iH := by
  obtain rfl : iG = oboudi_decG := Subsingleton.elim _ _
  obtain rfl : iH = oboudi_decH := Subsingleton.elim _ _
  unfold OboudiDegreeSequenceOrder.independencePolynomial
  refine Finset.sum_congr rfl fun r hr => ?_
  have hc := oboudi_indep_card_eq r (Finset.mem_range.1 hr)
  exact congrArg (fun m : ℕ => Polynomial.C (m : ℝ) * Polynomial.X ^ r) hc

theorem oboudi_treeG_isTree : oboudi_treeG.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have e01 : oboudi_treeG.Adj 0 1 := by decide
    have e02 : oboudi_treeG.Adj 0 2 := by decide
    have e14 : oboudi_treeG.Adj 1 4 := by decide
    have e16 : oboudi_treeG.Adj 1 6 := by decide
    have e17 : oboudi_treeG.Adj 1 7 := by decide
    have e23 : oboudi_treeG.Adj 2 3 := by decide
    have e45 : oboudi_treeG.Adj 4 5 := by decide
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
  · have h : oboudi_treeG.edgeFinset.card = 7 := by decide +kernel
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, h]

theorem oboudi_treeH_isTree : oboudi_treeH.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have e01 : oboudi_treeH.Adj 0 1 := by decide
    have e02 : oboudi_treeH.Adj 0 2 := by decide
    have e03 : oboudi_treeH.Adj 0 3 := by decide
    have e14 : oboudi_treeH.Adj 1 4 := by decide
    have e17 : oboudi_treeH.Adj 1 7 := by decide
    have e45 : oboudi_treeH.Adj 4 5 := by decide
    have e46 : oboudi_treeH.Adj 4 6 := by decide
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
  · have h : oboudi_treeH.edgeFinset.card = 7 := by decide +kernel
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, h]


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h8 := h 8 (by norm_num) oboudi_treeG oboudi_treeH oboudi_treeG_isTree oboudi_treeH_isTree (oboudi_lexGH _ _)
  obtain ⟨hne, -⟩ := h8
  exact hne (oboudi_indep_eq _ _)
