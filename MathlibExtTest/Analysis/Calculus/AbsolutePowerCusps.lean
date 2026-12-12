/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.AbsolutePowerCusps
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Real

-- Lebl's exercise: both actual derivatives exist everywhere, including at zero, and the
-- *next* derivative fails there. A value of Lean's totalized third derivative is not enough.
example : let f := fun x : ℝ => |x| ^ 3
    (∀ x, HasDerivAt f (3 * x * |x|) x) ∧ (∀ x, HasDerivAt (deriv f) (6 * |x|) x) ∧
      ¬ DifferentiableAt ℝ (deriv (deriv f)) 0 := by
  let f := fun x : ℝ => |x| ^ 3
  have hc : ContDiff ℝ (2 : ℕ) f := (contDiff_abs_pow_iff 3 2).mpr (Or.inr (by decide))
  have h₁ (x : ℝ) : deriv f x = 3 * x * |x| := by
    have h := iteratedDeriv_odd_abs_pow 1 1 (by decide) x
    norm_num [Nat.descFactorial, mul_assoc, f, iteratedDeriv_one] at h ⊢
    exact h
  have h₂ (x : ℝ) : deriv (deriv f) x = 6 * |x| := by
    have h := iteratedDeriv_odd_abs_pow 1 2 (by decide) x
    simpa [f, Nat.descFactorial, iteratedDeriv_succ] using h
  refine ⟨fun x => (h₁ x) ▸ (hc.differentiable (by norm_num) x).hasDerivAt,
    fun x => (h₂ x) ▸ ?_, ?_⟩
  · have hd := hc.differentiable_iteratedDeriv 1 (by norm_num) x
    rw [iteratedDeriv_one] at hd
    exact hd.hasDerivAt
  · simpa [f, iteratedDeriv_succ] using not_differentiableAt_critical_odd_abs_pow 1

-- An even power is smooth beyond its degree, including the constant case n=0.
example : ContDiff ℝ (12 : ℕ) (fun x : ℝ => |x| ^ 4) ∧
    ContDiff ℝ (12 : ℕ) (fun x : ℝ => |x| ^ 0) := by
  constructor <;> apply (contDiff_abs_pow_iff _ _).mpr <;> left <;> decide

-- For the fifth power the fourth derivative is continuous, but order five is excluded.
example : ContDiff ℝ (4 : ℕ) (fun x : ℝ => |x| ^ 5) ∧
    ¬ ContDiff ℝ (5 : ℕ) (fun x : ℝ => |x| ^ 5) := by
  rw [contDiff_abs_pow_iff, contDiff_abs_pow_iff]
  decide
