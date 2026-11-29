/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound

/-!
# Bounding Oesterlé's `J(U*)` by a dominating Dirichlet series: API checks
-/

@[expose] public section

open Complex MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity
open scoped ComplexOrder

/-- The kernel is nonnegative, here for `d = M = 1`, `σ = 1` and `x = 2`. -/
example : 0 ≤ OesterleDominatingSeriesBound.kernel 1 1 1 2 :=
  (oesterleIntegral_shift_kernel_nonneg_norm_le one_pos one_pos).2.1 1 2 (by norm_num)
    (by norm_num)

/-- The shift (3.4.1), for `d = M = 1` and `σ = 1`. -/
example (ψ : ℕ → ℂ) (H : ℂ → ℂ) :
    oesterleIntegral 1 1 ψ H (1 + 1 / 2) =
      (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I - 1 / 2) *
          (((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I + 1 / 2) *
            Gamma (((1 : ℝ) : ℂ) + t * I + 1 / 2) ^ 2) *
          LSeries ψ (((1 : ℝ) : ℂ) + t * I + 1 / 2) * H (((1 : ℝ) : ℂ) + t * I + 1 / 2) *
            ((((1 : ℝ) : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ :=
  (oesterleIntegral_shift_kernel_nonneg_norm_le one_pos one_pos).1 ψ H 1

/-- The bound (3.4.2) with `H = 0`, dominated by `φ = 0`. -/
example (ψ : ℕ → ℂ) :
    ‖oesterleIntegral 1 1 ψ (fun _ => 0) (1 + 1 / 2)‖ ≤
      ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I - 1 / 2) *
          (((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I + 1 / 2) *
            Gamma (((1 : ℝ) : ℂ) + t * I + 1 / 2) ^ 2) *
          LSeries (fun n => ((0 : ℕ → ℝ) n : ℂ)) (((1 : ℝ) : ℂ) + t * I) *
            ((((1 : ℝ) : ℂ) + t * I - 1 / 2) ^ 3)⁻¹).re :=
  (oesterleIntegral_shift_kernel_nonneg_norm_le one_pos one_pos).2.2 ψ (fun _ => 0) 0 0 1
    (by norm_num) (fun t => by simp) (fun n => by simp)
    (by
      unfold LSeriesSummable
      convert (summable_zero (α := ℂ)) using 1
      ext n
      simp [LSeries.term_def])

#check @oesterleIntegral_shift_kernel_nonneg_norm_le
