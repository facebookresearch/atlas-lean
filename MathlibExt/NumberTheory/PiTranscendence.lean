/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Algebraic.Defs

import Mathlib.RingTheory.Algebraic.Integral
import MathlibExt.NumberTheory.Lindemann

/-! # Transcendence of π -/

public section

/-- The real number `π` is transcendental over `ℚ`.

F. Lindemann, [*Ueber die Zahl π*](https://doi.org/10.1007/BF01446522),
*Mathematische Annalen* 20 (1882), 213–225. -/
theorem transcendental_pi : Transcendental ℚ Real.pi := by
  apply (transcendental_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mp
  change Transcendental ℚ (Real.pi : ℂ)
  intro hpi
  have hnegOne : IsAlgebraic ℚ (-1 : ℂ) := (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  have hI : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact hnegOne
  have hne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hexp := MathlibExt.NumberTheory.LindemannWanted.hermite_lindemann _ hne (hpi.mul hI)
  rw [Complex.exp_pi_mul_I] at hexp
  exact hexp hnegOne
