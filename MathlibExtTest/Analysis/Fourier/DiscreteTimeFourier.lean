/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.DiscreteTimeFourier
import Mathlib.Tactic.NormNum

/-! # Discrete-time Fourier transform tests -/

open MathlibExt.Analysis.Fourier.DiscreteTimeFourier
open scoped lp

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def impulse : ℓ¹(ℤ, ℂ) := lp.single 1 2 (3 + Complex.I)

-- Positive time index contributes at the negative Fourier coefficient, not the positive one.
example : fourierCoeff (dtft impulse) (-2) = 3 + Complex.I := by
  rw [fourierCoeff_dtft]
  norm_num [impulse, lp.single_apply]

example : fourierCoeff (dtft impulse) 2 = 0 := by
  rw [fourierCoeff_dtft]
  norm_num [impulse, lp.single_apply]

-- The complete character series at zero frequency returns this impulse's amplitude.
example : dtft impulse (0 : UnitAddCircle) = 3 + Complex.I := by
  rw [dtft_apply, tsum_eq_single (2 : ℤ)]
  · simp [impulse]
  · intro i hi
    rw [impulse, lp.single_apply_ne 1 2 _ hi, zero_mul]
