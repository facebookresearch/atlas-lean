/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder

/-!
# Tests for the cylinder masses of the Zeckendorf odometer's invariant measure

The admissible digits `y_2 y_3 y_4 y_5 = 1010` give the cylinder of `y_4 y_3 y_2`, ending in
a one, and the cylinder of `y_5 ⋯ y_2`, ending in a zero. Both have mass `1 / φ ^ 4`, so the digit
after a one vanishes almost surely. The zero digits `y_2 y_3 = 00` give a cylinder of mass
`1 / φ ^ 2`.
-/

open MeasureTheory MetaMathlibExt

namespace MathlibExtTest.NumberTheory

namespace ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder

variable (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
  (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)

private def digits1010 (i : ℕ) : Bool := decide (i = 2 ∨ i = 4)

private lemma digits1010_mem : digits1010 ∈ zeckAdic := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  simp only [digits1010, decide_eq_false_iff_not]
  omega

include hX hT in
-- A cylinder ending in a one: `y_4 = 1`.
private lemma mass_four :
    μ {x | ∀ i, 2 ≤ i → i ≤ 4 → x i = digits1010 i} =
      ENNReal.ofReal (1 / Real.goldenRatio ^ 4) := by
  have h := zeckOdometer_invariant_measure_cylinder μ hX hT (ℓ := 4) (by norm_num) digits1010_mem
  rwa [show digits1010 4 = true from rfl, ite_eq_left rfl] at h

include hX hT in
-- A cylinder ending in a zero: `y_5 = 0`.
private lemma mass_five :
    μ {x | ∀ i, 2 ≤ i → i ≤ 5 → x i = digits1010 i} =
      ENNReal.ofReal (1 / Real.goldenRatio ^ 4) := by
  have h := zeckOdometer_invariant_measure_cylinder μ hX hT (ℓ := 5) (by norm_num) digits1010_mem
  rwa [show digits1010 5 = false from rfl, ite_eq_right (by simp)] at h

include hX hT in
-- Both branches together: refining the cylinder after the digit `y_4 = 1` loses no mass.
example :
    μ {x | ∀ i, 2 ≤ i → i ≤ 5 → x i = digits1010 i} =
      μ {x | ∀ i, 2 ≤ i → i ≤ 4 → x i = digits1010 i} := by
  rw [mass_four μ hX hT, mass_five μ hX hT]

include hX hT in
-- The cylinder of the zero digits `y_2 y_3 = 00` has mass `1 / φ ^ 2`.
example :
    μ {x | ∀ i, 2 ≤ i → i ≤ 3 → x i = false} = ENNReal.ofReal (1 / Real.goldenRatio ^ 2) := by
  simpa using zeckOdometer_invariant_measure_cylinder μ hX hT (ℓ := 3) (by norm_num)
    (y := fun _ => false) (by simp [zeckAdic])

end ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder

end MathlibExtTest.NumberTheory
