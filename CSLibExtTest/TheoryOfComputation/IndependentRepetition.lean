/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.IndependentRepetition
import Mathlib.Tactic.NormNum

/-!
# Tests for independent repetition

`CSLibExtTest.TheoryOfComputation.IndependentRepetition.twoSeedTest` queries each seed's Boolean
position twice. The all-true proof is complete, while the identity proof accepts exactly one seed.
`CSLibExtTest.TheoryOfComputation.IndependentRepetition.half_acceptance` and
`CSLibExtTest.TheoryOfComputation.IndependentRepetition.complete_acceptance` compute these
probabilities. The examples use `IndependentRepetitionWanted.independent_repetition_wanted` to
check accepting and rejecting tuples, probability multiplication, completeness, soundness with
`ε = 1/2`, repeated query positions, seed information, and zero repetitions.
-/

namespace CSLibExtTest.TheoryOfComputation.IndependentRepetition

open LocalTestWanted IndependentRepetitionWanted

private def twoSeedTest : LocalTest Bool Bool Bool (Fin 2) where
  query := fun ri => ri.1
  decision := fun _ a => a 0 && a 1

private lemma half_acceptance : twoSeedTest.acceptanceProb id = 1 / 2 := by
  norm_num [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
    LocalTest.passes, twoSeedTest, Finset.filter_insert, Finset.filter_singleton]

private lemma complete_acceptance : twoSeedTest.acceptanceProb (fun _ => true) = 1 := by
  norm_num [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
    LocalTest.passes, twoSeedTest, Finset.filter_insert, Finset.filter_singleton]

example : (independentRepetition twoSeedTest 2).passes id (fun _ => true) := by
  rw [(independent_repetition_wanted twoSeedTest 2).1]
  intro j
  rfl

example : ¬ (independentRepetition twoSeedTest 2).passes id (fun j => j == 0) := by
  rw [(independent_repetition_wanted twoSeedTest 2).1]
  intro h
  have := h 1
  norm_num [LocalTest.passes, twoSeedTest] at this

example : (independentRepetition twoSeedTest 2).acceptanceProb id = 1 / 4 := by
  rw [(independent_repetition_wanted twoSeedTest 2).2.1, half_acceptance]
  norm_num

example : ∀ π ∈ ({fun _ : Bool => true} : Set (Bool → Bool)),
    (independentRepetition twoSeedTest 3).acceptanceProb π = 1 := by
  apply (independent_repetition_wanted twoSeedTest 3).2.2.1
  intro π hπ
  obtain rfl := Set.mem_singleton_iff.mp hπ
  exact complete_acceptance

example : ∀ π ∈ ({id} : Set (Bool → Bool)),
    (independentRepetition twoSeedTest 3).acceptanceProb π ≤ (1 - (1 / 2 : ℝ)) ^ 3 := by
  apply (independent_repetition_wanted twoSeedTest 3).2.2.2.1 _ (1 / 2) (by norm_num)
    (by norm_num)
  intro π hπ
  obtain rfl := Set.mem_singleton_iff.mp hπ
  norm_num [half_acceptance]

example : ((independentRepetition twoSeedTest 3).queryTrace (fun _ => true)).length = 6 := by
  simpa using (independent_repetition_wanted twoSeedTest 3).2.2.2.2.1 (fun _ => true)

example : (independentRepetition twoSeedTest 2).query ((fun _ => true), (0, 0)) =
    (independentRepetition twoSeedTest 2).query ((fun _ => true), (0, 1)) := by
  rfl

example : uniformSeedInformation (Fin 3 → Bool) = 3 * uniformSeedInformation Bool := by
  exact (independent_repetition_wanted twoSeedTest 3).2.2.2.2.2

example : uniformSeedInformation Bool = 1 := by
  simp only [uniformSeedInformation, MeasureTheory.Measure.uniformOfFinset_apply_singleton,
    Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_bool,
    ENNReal.toReal_inv, Nat.cast_ofNat, Real.logb_inv]
  norm_num

example : (independentRepetition twoSeedTest 0).acceptanceProb id = 1 := by
  simpa using (independent_repetition_wanted twoSeedTest 0).2.1 id

example : (independentRepetition twoSeedTest 0).passes id Fin.elim0 := by
  rw [(independent_repetition_wanted twoSeedTest 0).1]
  intro j
  exact j.elim0

end CSLibExtTest.TheoryOfComputation.IndependentRepetition
