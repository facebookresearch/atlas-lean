/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.NandCircuits

open MeasureTheory Set Cslib.Circuits Cslib.Circuits.NandPAC Cslib.MachineLearning.PACLearning
open scoped ENNReal

-- No sample can rule out the zero-gate projection on the single input. It disagrees everywhere
-- with the constant-false target under a point mass at the all-true input.
example : badSamples (n := 1) (Measure.dirac fun _ ↦ true) (fun _ ↦ false) 0 0 (1 / 100) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  let h : (Fin 1 → Bool) → Bool := fun u ↦ u 0
  refine ⟨h, mem_computableFunctions.mpr ?_, ?_, fun i ↦ i.elim0⟩
  · exact ⟨Circuit.wiring _ (fun _ ↦ 0), fun _ ↦ rfl, le_rfl⟩
  · simp [trueError, Measure.dirac_apply', MeasurableSet.of_discrete, h]

-- The complement statement quantifies over all consistent candidates on the same draw.
example {n s m : ℕ} (hn : n ≤ s) (hs : 2 ≤ s) (hm : 1400 * (s : ℝ) * Real.log s ≤ m)
    (D : Measure (Fin n → Bool)) [IsProbabilityMeasure D] (f : (Fin n → Bool) → Bool) :
    (1 - 1 / 1000 : ℝ≥0∞) ≤ Measure.pi (fun _ : Fin m ↦ D)
      {x | ∀ h ∈ computableFunctions nand n s, (∀ i, h (x i) = f (x i)) →
        trueError D f h ≤ 1 / 100} := by
  have heq : {x : Fin m → Fin n → Bool | ∀ h ∈ computableFunctions nand n s,
      (∀ i, h (x i) = f (x i)) → trueError D f h ≤ 1 / 100} = (badSamples D f s m (1 / 100))ᶜ := by
    ext x
    constructor
    · rintro good ⟨h, hh, high, fits⟩
      exact high.not_ge (good h hh fits)
    · intro noBad h hh fits
      exact le_of_not_gt fun high ↦ noBad ⟨h, hh, high, fits⟩
  rw [heq, prob_compl_eq_one_sub MeasurableSet.of_discrete]
  exact tsub_le_tsub_left (badSamples_le_one_thousandth hn hs hm D f) 1
