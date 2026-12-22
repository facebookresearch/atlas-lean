/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.LocalTestConstraintGraph

/-!
# Tests for local-test constraint graphs

The private fixtures
`CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.conjunctionTest` and
`CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.conflictingTest` use two positions,
two symbols, two seeds, and two queries. The former accepts precisely the all-true proof;
the latter repeats a query and imposes opposite requirements on the two seeds.
`CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.optimalLabelling` satisfies three
of the four edges of the latter. The private helper
`CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.conflicting_acceptance` computes
acceptance one half for every proof, and
`CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.optimal_violation` computes
the fraction of violated edges of the displayed labelling. The examples apply
`LocalTestConstraintGraphWanted.local_test_constraint_graph_wanted` to establish
satisfiability and unsatisfiability. A direct computation shows the per-labelling bound is
attained by `CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.optimalLabelling`.
`CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.conflicting_extrema` uses the
theorem's attainment and minimum bound to compute both extrema.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009.

Source: I. Dinur, “The PCP Theorem by Gap Amplification”, *Journal of the ACM* 54(3), 2007.
-/

namespace CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph

open LocalTestWanted LocalTestConstraintGraphWanted

private def conjunctionTest : LocalTest (Fin 2) Bool (Fin 2) (Fin 2) where
  query e := e.2
  decision _ a := a 0 && a 1

private def conflictingTest : LocalTest (Fin 2) Bool (Fin 2) (Fin 2) where
  query _ := 0
  decision r a := if r = 0 then a 0 else !a 0

private def optimalLabelling : Labelling (Fin 2) Bool (Fin 2) (Fin 2) :=
  (fun _ => false, fun r i => decide (r = 0 ∧ i = 0))

example : conjunctionTest.acceptanceProb (fun _ => true) = 1 := by
  norm_num [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, LocalTest.passes, conjunctionTest]

example : conjunctionTest.acceptanceProb (fun _ => false) = 0 := by
  norm_num [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, LocalTest.passes, conjunctionTest]

example : ∃ σ : Labelling (Fin 2) Bool (Fin 2) (Fin 2),
    ∀ e, edgeSatisfied conjunctionTest σ e := by
  apply (local_test_constraint_graph_wanted conjunctionTest).1.2
  refine ⟨fun _ => true, ?_⟩
  norm_num [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, LocalTest.passes, conjunctionTest]

private theorem conflicting_acceptance (π : Fin 2 → Bool) :
    conflictingTest.acceptanceProb π = 1 / 2 := by
  cases h : π 0 <;>
    norm_num [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, LocalTest.passes, conflictingTest, Finset.univ_fin2,
      Finset.filter_insert, Finset.filter_singleton, h]

example : ¬ ∃ σ : Labelling (Fin 2) Bool (Fin 2) (Fin 2),
    ∀ e, edgeSatisfied conflictingTest σ e := by
  rw [(local_test_constraint_graph_wanted conflictingTest).1]
  rintro ⟨π, hπ⟩
  rw [conflicting_acceptance] at hπ
  norm_num at hπ

example : ¬ edgeSatisfied conflictingTest
    (⟨fun _ => false, fun _ _ => false⟩ : Labelling (Fin 2) Bool (Fin 2) (Fin 2))
    (0, 1) := by
  simp [edgeSatisfied, conflictingTest]

example : conflictingTest.decision 0 (optimalLabelling.2 0) = true ∧
    ¬ edgeSatisfied conflictingTest optimalLabelling (0, 0) ∧
    edgeSatisfied conflictingTest optimalLabelling (0, 1) := by
  simp [edgeSatisfied, conflictingTest, optimalLabelling]

private theorem optimal_violation : violationFraction conflictingTest optimalLabelling = 1 / 4 := by
  norm_num [violationFraction, edgeSatisfied, conflictingTest, optimalLabelling,
    ← Finset.univ_product_univ, Finset.univ_fin2]
  rw [Finset.filter_product (fun r : Fin 2 => r = 0) (fun i : Fin 2 => i = 0)]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

example : (1 - conflictingTest.acceptanceProb optimalLabelling.1) /
    (Fintype.card (Fin 2) : ℝ) = violationFraction conflictingTest optimalLabelling := by
  rw [conflicting_acceptance, optimal_violation]
  norm_num

/-- `CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph.conflicting_extrema` exhibits
a test with maximum acceptance one half and minimum violation one quarter. -/
public theorem conflicting_extrema :
    ∃ T : LocalTest (Fin 2) Bool (Fin 2) (Fin 2),
      maxAcceptance T = 1 / 2 ∧ unsat T = 1 / 4 := by
  refine ⟨conflictingTest, ?_⟩
  have h := local_test_constraint_graph_wanted conflictingTest
  have hmax : maxAcceptance conflictingTest = 1 / 2 := by
    obtain ⟨π, hπ⟩ := h.2.2.2.1.1
    rw [← hπ, conflicting_acceptance]
  have hlower := h.2.2.1
  rw [hmax] at hlower
  have hupper := h.2.2.2.2.2 (Set.mem_range_self optimalLabelling)
  rw [optimal_violation] at hupper
  norm_num at hlower
  exact ⟨hmax, le_antisymm hupper hlower⟩

end CSLibExtTest.TheoryOfComputation.LocalTestConstraintGraph
