/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Iterated derivatives of `y ↦ y ^ (-s)` via the Gamma function

For `Re s > 0` and `x > 0`, the `m`-th derivative of `y ↦ (y : ℂ) ^ (-s)` at `x` is
`(-1)^m (Γ(s + m) / Γ(s)) x ^ (-s - m)`.

## Main declarations

* `Complex.iteratedDeriv_ofReal_cpow_neg`
-/

@[expose] public section

open scoped Real
open Complex

namespace Complex

/-- For `Re s > 0` and `x > 0`, `iteratedDeriv m (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x =
(-1)^m (Γ(s + m) / Γ(s)) x ^ (-s - m)`. -/
theorem iteratedDeriv_ofReal_cpow_neg (m : ℕ) (s : ℂ) (x : ℝ) (hs : s.re > 0) (hx : x > 0) :
    iteratedDeriv m (fun y : ℝ => (y : ℂ) ^ (-s)) x =
      (-1 : ℂ) ^ m * (Complex.Gamma (s + m) / Complex.Gamma s) *
        (x : ℂ) ^ (-s - m) := by
  induction m generalizing x with
  | zero =>
      simp only [iteratedDeriv_zero, Nat.cast_zero, add_zero, pow_zero, one_mul, sub_zero]
      rw [div_self (Complex.Gamma_ne_zero_of_re_pos hs), one_mul]
  | succ m ih =>
      rw [iteratedDeriv_succ]
      have hlocal :
          iteratedDeriv m (fun y : ℝ => (y : ℂ) ^ (-s)) =ᶠ[nhds x]
            fun y : ℝ =>
              (-1 : ℂ) ^ m * (Complex.Gamma (s + m) / Complex.Gamma s) *
                (y : ℂ) ^ (-s - m) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih y hy
      rw [hlocal.deriv_eq]
      have hpow :
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s - m))
            ((-s - m) * (x : ℂ) ^ (-s - m - 1)) x := by
        apply hasDerivAt_ofReal_cpow_const hx.ne'
        intro hzero
        have hre := congrArg Complex.re hzero
        norm_num at hre
        linarith
      rw [(hpow.const_mul
        ((-1 : ℂ) ^ m * (Complex.Gamma (s + m) / Complex.Gamma s))).deriv]
      have hsm : s + (m : ℂ) ≠ 0 := by
        intro hzero
        have hre := congrArg Complex.re hzero
        norm_num at hre
        linarith
      rw [show s + (m + 1 : ℕ) = (s + m) + 1 by push_cast; ring,
        Complex.Gamma_add_one (s + m) hsm]
      push_cast
      ring_nf

end Complex
