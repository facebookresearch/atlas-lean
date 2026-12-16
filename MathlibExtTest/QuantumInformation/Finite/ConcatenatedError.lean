/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.ConcatenatedError
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the error recursion

Take the saturated one-level estimate with scale `3` and starting error `1/6`.
The first level misses the target `1/48`, and the second attains it exactly.
-/

namespace MathlibExt.QuantumInformation

private noncomputable def errors : ℕ → ℝ
  | 0 => 1 / 6
  | n + 1 => 3 * errors n ^ 2

private theorem errors_nonneg (j : ℕ) : 0 ≤ errors j := by
  cases j with
  | zero => norm_num [errors]
  | succ j => exact mul_nonneg (by norm_num) (sq_nonneg _)

example (k : ℕ) : errors k ≤ (1 / 2 : ℝ) ^ (2 ^ k) / 3 := by
  convert concatenatedError_le (by norm_num : (0 : ℝ) < 3) errors_nonneg
    (fun _ => le_rfl) k using 1
  norm_num [errors]

example : 1 / 48 < errors 1 ∧ errors 2 = 1 / 48 := by norm_num [errors]

example (k : ℕ) (hk : 2 ≤ k) : errors k ≤ 1 / 48 := by
  apply concatenatedError_le_of_depth (c := 3) (by norm_num) errors_nonneg (fun _ => le_rfl)
  · norm_num [errors]
  · norm_num [errors]
  · norm_num
  · norm_num
  · have he : (3 : ℝ) * (1 / 48) = (3 * errors 0) ^ 4 := by norm_num [errors]
    have hn : Real.log (3 * errors 0) ≠ 0 :=
      ne_of_lt (Real.log_neg (by norm_num [errors]) (by norm_num [errors]))
    rw [he, Real.log_pow, mul_div_cancel_right₀ _ hn]
    have hfour : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    change Real.logb 2 (4 : ℝ) ≤ (k : ℝ)
    rw [hfour, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact_mod_cast hk

-- A single integer-valued schedule works for all small targets, including those reached at level 0.
open Asymptotics Topology in
example : ∃ depth : ℝ → ℕ,
    (fun ε ↦ (depth ε : ℝ)) =O[𝓝[>] 0] (fun ε ↦ Real.log (Real.log (1 / ε))) ∧
    ∀ ε : ℝ, 0 < 3 * ε → 3 * ε < 1 → ∀ k ≥ depth ε, errors k ≤ ε := by
  have hp₀ : 0 < 3 * errors 0 := by norm_num [errors]
  have hp₁ : 3 * errors 0 < 1 := by norm_num [errors]
  refine ⟨fun ε ↦ ⌈Real.logb 2 (Real.log (3 * ε) / Real.log (3 * errors 0))⌉₊,
    concatenatedError_depth_isBigO (by norm_num) hp₀ hp₁, ?_⟩
  intro ε hε₀ hε₁ k hk
  exact concatenatedError_le_of_depth (by norm_num) errors_nonneg (fun _ ↦ le_rfl) hp₀ hp₁
    hε₀ hε₁ (Nat.ceil_le.mp hk)

end MathlibExt.QuantumInformation
