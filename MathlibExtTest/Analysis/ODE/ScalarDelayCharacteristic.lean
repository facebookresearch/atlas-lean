/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for scalar linear delay equations

Concrete instances of the characteristic-root criterion for `ζ + c - a e^{-ζ u} = 0`, of the
comparison bounds, and of the delayed logistic inequality.
-/

@[expose] public section

open Filter Set
open MathlibExt.Analysis.ODE.ScalarDelayCharacteristic

namespace MathlibExtTest.Analysis.ODE.ScalarDelayCharacteristic

/-! ### Characteristic roots -/

-- With `a = 1 < c = 2` and delay `3`, every characteristic root is in the open left half-plane.
example : ∀ ζ : ℂ, ζ + (2 : ℝ) - (1 : ℝ) * Complex.exp (-(ζ * (3 : ℝ))) = 0 → ζ.re < 0 :=
  (forall_re_neg_iff (by norm_num) (by norm_num)).2 (by norm_num)

-- A negative `a` with `|a| < c` also gives delay-independent stability.
example {ζ : ℂ} (h : ζ + (2 : ℝ) - (-1 : ℝ) * Complex.exp (-(ζ * (5 : ℝ))) = 0) : ζ.re < 0 :=
  re_neg_of_eq_zero (by norm_num) (by norm_num) h

-- With `a = c = 2`, `ζ = 0` is a root, so the criterion fails at equality.
example : ¬ ∀ ζ : ℂ, ζ + (2 : ℝ) - (2 : ℝ) * Complex.exp (-(ζ * (3 : ℝ))) = 0 → ζ.re < 0 := by
  intro h
  have := h 0 (by simp)
  simp at this

-- With `a = 3 > c = 2`, there is a positive real root; the criterion fails.
example : ¬ ∀ ζ : ℂ, ζ + (2 : ℝ) - (3 : ℝ) * Complex.exp (-(ζ * (1 : ℝ))) = 0 → ζ.re < 0 := by
  rw [forall_re_neg_iff (by norm_num) (by norm_num)]
  norm_num

example : ∃ r : ℝ, 0 ≤ r ∧ r + 2 - 3 * Real.exp (-(r * 1)) = 0 :=
  exists_nonneg_root_of_le (by norm_num) (by norm_num)

-- The root found for `a = 3 > c = 2` is positive: `r = 0` is not a root there.
example : (0 : ℝ) + 2 - 3 * Real.exp (-(0 * 1)) ≠ 0 := by norm_num

-- With no delay the criterion still holds, at `a = c` the real root is `r = 0`, and the
-- equivalence itself rules out `a = c`.
example {ζ : ℂ} (h : ζ + (2 : ℝ) - (1 : ℝ) * Complex.exp (-(ζ * (0 : ℝ))) = 0) : ζ.re < 0 :=
  re_neg_of_eq_zero le_rfl (by norm_num) h

example : ∃ r : ℝ, 0 ≤ r ∧ r + 2 - 2 * Real.exp (-(r * 3)) = 0 :=
  exists_nonneg_root_of_le (by norm_num) le_rfl

example : ¬ ∀ ζ : ℂ, ζ + (2 : ℝ) - (2 : ℝ) * Complex.exp (-(ζ * (3 : ℝ))) = 0 → ζ.re < 0 :=
  (forall_re_neg_iff (by norm_num) (by norm_num)).not.2 (lt_irrefl 2)

/-! ### Comparison bounds -/

-- `f(t) = 3 e^{-2t}` has `f' = 0 - 2 f`; the bound is attained.
example (t : ℝ) (ht : 0 ≤ t) :
    3 * Real.exp (-(2 * t)) ≤ 0 / 2 + max (3 * Real.exp (-(2 * 0)) - 0 / 2) 0 *
      Real.exp (-(2 * (t - 0))) :=
  le_of_hasDerivWithinAt_le (f := fun t => 3 * Real.exp (-(2 * t)))
    (f' := fun t => 3 * (Real.exp (-(2 * t)) * (-(2 * 1)))) (K := 0) (by norm_num)
    (by fun_prop)
    (fun t _ => (((hasDerivAt_id' t).const_mul 2).neg.exp.const_mul 3).hasDerivWithinAt)
    (fun t _ => by ring_nf; rfl) ht

-- A solution of `f' = 1 - f` starting above `1` is eventually below `1 + ε`.
example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, 1 + Real.exp (-t) ≤ 1 / 1 + ε :=
  eventually_le_of_hasDerivWithinAt_le (f := fun t => 1 + Real.exp (-t))
    (f' := fun t => Real.exp (-t) * (-1)) (g := fun _ => 1) (t₀ := 0) (by norm_num)
    (by fun_prop) (fun t _ => ((hasDerivAt_neg t).exp.const_add 1).hasDerivWithinAt)
    (fun ε hε => Eventually.of_forall fun _ => by linarith) (fun t _ => by ring_nf; rfl) hε

-- A solution of `f' = 2 - f` starting below `2` is eventually above `2 - ε`.
example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, 2 / 1 - ε ≤ 2 - Real.exp (-t) :=
  eventually_ge_of_hasDerivWithinAt_ge (f := fun t => 2 - Real.exp (-t))
    (f' := fun t => -(Real.exp (-t) * (-1))) (g := fun _ => 2) (t₀ := 0) (by norm_num)
    (by fun_prop) (fun t _ => ((hasDerivAt_neg t).exp.const_sub 2).hasDerivWithinAt)
    (fun ε hε => Eventually.of_forall fun _ => by linarith) (fun t _ => by ring_nf; rfl) hε

/-! ### The delayed logistic inequality -/

-- The constant `x = 2` solves `x' = (3 - x) x(t - 1) - x` (`M = 3`, `β = c = 1`), so the bound
-- `max (M - c / β) 0 = 2` cannot be lowered.
example {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, (fun _ : ℝ => (2 : ℝ)) t ≤ max (3 - 1 / 1) 0 + δ :=
  eventually_le_of_delayed_logistic (x := fun _ => 2) (x' := fun _ => 0) (u := 1) (M := 3)
    (by norm_num) (by norm_num) (by norm_num) continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) hδ

example : max ((3 : ℝ) - 1 / 1) 0 = 2 := by norm_num

-- The same bound with no delay.
example {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, (fun _ : ℝ => (2 : ℝ)) t ≤ max (3 - 1 / 1) 0 + δ :=
  eventually_le_of_delayed_logistic (x := fun _ => 2) (x' := fun _ => 0) (u := 0) (M := 3)
    le_rfl (by norm_num) (by norm_num) continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) hδ

-- With `c ≥ β M` the bound is `0`: here `M = 1`, `β = 1`, `c = 2`.
example : max ((1 : ℝ) - 2 / 1) 0 = 0 := by norm_num

end MathlibExtTest.Analysis.ODE.ScalarDelayCharacteristic
