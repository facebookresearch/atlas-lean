/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

import PhyslibExt.ClassicalMechanics.ScalarField.EnergyCurrent

/-!
# Time-translation current checks

## i. Overview

Checks for `PhyslibExt.ClassicalMechanics.ScalarField.timeTranslationCurrent`: for the kinetic
density `L(u, v, w) = v ^ 2 / 2` the current is `(φ_t ^ 2 / 2, 0)`.
-/

namespace PhyslibExtTest.ClassicalMechanics.ScalarField

open PhyslibExt.ClassicalMechanics.ScalarField

/-- For `L(u, v, w) = v ^ 2 / 2`, the energy density is `φ_t ^ 2 / 2` and the flux is zero. -/
example (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    timeTranslationCurrent φ (fun z => z.2.1 ^ 2 / 2) p = (fderiv ℝ φ p (1, 0) ^ 2 / 2, 0) := by
  have hd (z : ℝ × ℝ × ℝ) :
      fderiv ℝ (fun z : ℝ × ℝ × ℝ => z.2.1 ^ 2 / 2) z =
        z.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
    let π : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h := ((π.hasFDerivAt (x := z)).pow 2).mul_const (2⁻¹ : ℝ)
    have hf : (fun z : ℝ × ℝ × ℝ => z.2.1 ^ 2 / 2) = fun z => π z ^ 2 * 2⁻¹ := by
      funext z
      simp [π, div_eq_mul_inv]
    rw [hf, h.fderiv]
    refine ContinuousLinearMap.ext fun w => ?_
    simp [π]
    ring
  simp only [timeTranslationCurrent, hd]
  ext
  · simp
    ring
  · simp

end PhyslibExtTest.ClassicalMechanics.ScalarField
