/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

/-! Tests for the absolute-spectrum module: a parameter set in the regime, the parabola value
at the origin, the minimal speed, and the leading absolute-spectrum threshold at and above
`c*`. -/

open Set

namespace DomainsTest.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

open Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion
open Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion.Params

/-- `D_i = 4`, `D_g = 1/2`, `λ = 1`: `D_i > 4 D_g > 0`, so `c* = 2√4 = 4`. -/
noncomputable def P : Params := { Di := 4, Dg := 1 / 2, lam := 1, c := 4 }

theorem admissible_P : P.Admissible :=
  ⟨by norm_num [P], by norm_num [P], by norm_num [P]⟩

/-- The minimal speed of this landscape is `4`. -/
theorem minimalSpeed_P : P.minimalSpeed = 4 := by
  rw [minimalSpeed]
  have : Real.sqrt (P.lam * P.Di) = 2 := by
    rw [show P.lam * P.Di = (2 : ℝ) ^ 2 by norm_num [P], Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

/-- The leading parabola is `λ = 1` at `k = 0`. -/
theorem essBoundary_P : P.essBoundary true 0 = (1 : ℂ) := by
  simp [P]

/-- At `c = c* = 4` the leading absolute spectrum sits in the open left half-line, since its
supremum `λ − c²/(4 D_i) = 1 − 16/16 = 0` is nonpositive. -/
theorem absSpectrumPlus_at_cstar :
    P.absSpectrumPlus ⊆ Set.Iio 0 ↔ P.lam ≤ P.c ^ 2 / (4 * P.Di) := by
  exact P.absSpectrumPlus_subset_iff

/-- Its supremum is exactly `0` at `c = c*`. -/
theorem sup_zero_at_cstar : P.lam - P.c ^ 2 / (4 * P.Di) = 0 := by
  refine P.absSpectrumPlus_sup_eq_zero_at_minimalSpeed admissible_P ?_
  rw [minimalSpeed_P]; rfl

/-- The trailing absolute spectrum always sits in the open left half-line. -/
theorem minus_subset : P.absSpectrumMinus ⊆ Set.Iio 0 :=
  P.absSpectrumMinus_subset admissible_P

end DomainsTest.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion
