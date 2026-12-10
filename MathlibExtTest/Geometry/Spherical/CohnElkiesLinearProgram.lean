/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.CohnElkiesLinearProgram
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.NormNum

open MeasureTheory MathlibExt.Geometry.CohnElkies MathlibExt.Geometry.PackingBounds
open scoped FourierTransform SchwartzMap

-- A concrete unnormalized test function: on the one-point space the Fourier transform is the
-- identity. Requiring the Fourier value at zero to be one would wrongly exclude this witness.
example : ∃ f : FullAdmissible 0, 𝓕 f.function 0 = 2 ∧ fullQuotient f = 1 := by
  let φ : TestFunction 0 :=
    (show HasCompactSupport (fun _ : Euclidean 0 ↦ (2 : ℂ)) from
      HasCompactSupport.of_compactSpace _).toSchwartzMap contDiff_const
  have hφ (x : Euclidean 0) : φ x = 2 := rfl
  have hF (x : Euclidean 0) : 𝓕 φ x = 2 := by
    rw [Subsingleton.elim x 0, SchwartzMap.fourier_coe, Real.fourier_eq,
      volume_euclideanSpace_eq_dirac, integral_dirac]
    simp [hφ]
  let f : FullAdmissible 0 := ⟨φ, by simp [hφ], by simp [hF], by simp [hF], by simp [hF], by
    intro x hx
    norm_num [Subsingleton.elim x 0] at hx⟩
  exact ⟨f, hF 0, by change (φ 0).re / (𝓕 φ 0).re = 1; norm_num [hφ, hF]⟩

-- In dimension two the quotient lower bound has the unit disk's area in the denominator.
example (f : FullAdmissible 2) : Real.pi⁻¹ ≤ fullQuotient f := by
  simpa [unitBallVolume, Real.Gamma_add_one] using f.inv_unitBallVolume_le_fullQuotient

-- In particular, the infimum over all feasible functions gives the indicated dimension-two bound.
example : (1 / 4 : ℝ) ≤ fullLinearProgram 2 := by
  convert inv_two_pow_le_fullLinearProgram 2 using 1
  norm_num

-- The exterior sign restriction includes the sphere itself.
example (f : FullAdmissible 1) :
    (f.function (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).re ≤ 0 :=
  f.outside_nonpos _ (by simp)
