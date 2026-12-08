import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.Sort
import Mathlib.Topology.Algebra.Polynomial

open Finset Polynomial SimpleGraph
open scoped Polynomial

/-- The list of all vertex degrees, sorted in nonincreasing order. -/
def OboudiDegreeSequenceOrder.degreeSequence {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : List ℕ :=
  (List.ofFn fun v : Fin n => G.degree v).mergeSort (fun a b => decide (b ≤ a))

/-- The first differing entry of the two sorted degree sequences is greater for G. -/
def OboudiDegreeSequenceOrder.DegreeLexGreater {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ i : Fin n,
    (OboudiDegreeSequenceOrder.degreeSequence H).getD i.val 0 <
      (OboudiDegreeSequenceOrder.degreeSequence G).getD i.val 0 ∧
    ∀ j : Fin n, j < i →
      (OboudiDegreeSequenceOrder.degreeSequence G).getD j.val 0 =
        (OboudiDegreeSequenceOrder.degreeSequence H).getD j.val 0

/-- The coefficient of X^r counts independent vertex sets of cardinality r. -/
noncomputable def OboudiDegreeSequenceOrder.independencePolynomial {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ[X] :=
  ∑ r ∈ range (n + 1), C ((G.indepSetFinset r).card : ℝ) * X ^ r

/-- Oboudi's strict graph order, with the greatest real root of G as left endpoint. -/
def OboudiDegreeSequenceOrder.GraphGreater {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  OboudiDegreeSequenceOrder.independencePolynomial G ≠
    OboudiDegreeSequenceOrder.independencePolynomial H ∧
    ∃ ξ : ℝ, IsGreatest {x | (OboudiDegreeSequenceOrder.independencePolynomial G).eval x = 0} ξ ∧
      ∀ x ∈ Set.Icc ξ 0,
        (OboudiDegreeSequenceOrder.independencePolynomial G).eval x ≤
          (OboudiDegreeSequenceOrder.independencePolynomial H).eval x

/-- Oboudi, arXiv:1303.3222v1, §6, Question 1. -/
def wishpool_target_prop : Prop := by
  classical
  exact ∀ (n : ℕ), 0 < n → ∀ (G H : SimpleGraph (Fin n)),
    G.IsTree → H.IsTree →
      OboudiDegreeSequenceOrder.DegreeLexGreater G H → OboudiDegreeSequenceOrder.GraphGreater G H
