/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.PerpendicularAxisTheorem

import Mathlib.Tactic.NormNum

/-!
# Tests for the perpendicular-axis theorem

Dirac masses at `(1, 2, 0)` and `(1, 2, 3)` exercise planar equality and a strictly
positive residual, respectively, using `MathlibExt.Physics.perpendicularAxis_momentsOfInertia`.
-/

namespace MathlibExtTest.Physics.PerpendicularAxisTheorem

open MeasureTheory

example :
    let μ := Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 0])
    let Iₓ : ℝ := ∫ r, (r 1) ^ 2 + (r 2) ^ 2 ∂μ
    let Iᵧ : ℝ := ∫ r, (r 0) ^ 2 + (r 2) ^ 2 ∂μ
    let I_z : ℝ := ∫ r, (r 0) ^ 2 + (r 1) ^ 2 ∂μ
    I_z = Iₓ + Iᵧ ∧ Iₓ + Iᵧ - I_z = 0 ∧ μ {r | r 2 ≠ 0} = 0 := by
  dsimp only
  have h := MathlibExt.Physics.perpendicularAxis_momentsOfInertia
    (Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 0])) (integrable_dirac (by simp))
  have hplane : Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 0]) {r | r 2 ≠ 0} = 0 := by
    simp
  refine ⟨h.2.2.mpr hplane, ?_, hplane⟩
  rw [h.1]
  simp

example :
    let μ := Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 3])
    let Iₓ : ℝ := ∫ r, (r 1) ^ 2 + (r 2) ^ 2 ∂μ
    let Iᵧ : ℝ := ∫ r, (r 0) ^ 2 + (r 2) ^ 2 ∂μ
    let I_z : ℝ := ∫ r, (r 0) ^ 2 + (r 1) ^ 2 ∂μ
    Iₓ + Iᵧ - I_z = 18 ∧ 0 < Iₓ + Iᵧ - I_z ∧
      I_z ≠ Iₓ + Iᵧ ∧ μ {r | r 2 ≠ 0} ≠ 0 := by
  dsimp only
  have h := MathlibExt.Physics.perpendicularAxis_momentsOfInertia
    (Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 3])) (integrable_dirac (by simp))
  have hoff : Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 3]) {r | r 2 ≠ 0} ≠ 0 := by
    simp
  have hresidual :
      (∫ r, (r 1) ^ 2 + (r 2) ^ 2 ∂Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 3])) +
        (∫ r, (r 0) ^ 2 + (r 2) ^ 2 ∂Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 3])) -
        (∫ r, (r 0) ^ 2 + (r 1) ^ 2 ∂Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 2, 3])) = 18 := by
    rw [h.1]
    norm_num
  refine ⟨hresidual, ?_, fun heq => hoff (h.2.2.mp heq), hoff⟩
  rw [hresidual]
  norm_num

end MathlibExtTest.Physics.PerpendicularAxisTheorem
