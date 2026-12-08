/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for positivity criteria for scalar functions on a half-line

* `t ↦ e^{-t}` solves `d' = -d`, and the lemma gives its positivity on `[0, ∞)`.
* A solution of `d' = (1 - y(t) / (1 + d)) d` with `y` continuous and `d(0) > 0` stays positive:
  the coefficient is singular where `d = -1`, which a nonnegative solution never reaches.
* A function nonnegative on `[0, ∞)` with derivative `1 - x²` is positive at every `t > 0`: where
  it would vanish, its derivative would be `1`.
* A function with `u(0) = 1` and derivative `x² - 2 u` on `[0, ∞)`, for any `x`, stays positive,
  since its derivative is at least `-2 u`.
-/

namespace MathlibExtTest.Analysis.ODE.ScalarLinearPositivity

open Set MathlibExt.Analysis.ODE.ScalarLinearPositivity

example {t : ℝ} (ht : 0 ≤ t) : 0 < Real.exp (-t) :=
  pos_of_hasDerivAt_eq_mul (d := fun s => Real.exp (-s)) (g := fun _ => -1)
    (fun s _ => by simpa using (hasDerivAt_neg s).exp)
    (fun _ _ _ => continuousWithinAt_const) (by simp) ht

example (d y : ℝ → ℝ) (hy : Continuous y)
    (hd : ∀ t, 0 ≤ t → HasDerivAt d ((1 - y t / (1 + d t)) * d t) t) (h0 : 0 < d 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < d t :=
  pos_of_hasDerivAt_eq_mul hd (fun s hs hnn => (continuousAt_const.sub
    (hy.continuousAt.div (continuousAt_const.add (hd s hs).continuousAt)
      (show 1 + d s ≠ 0 by linarith))).continuousWithinAt) h0 ht

example (x : ℝ → ℝ) (hx : ∀ τ, 0 ≤ τ → 0 ≤ x τ) (hd : ∀ τ, HasDerivAt x (1 - x τ ^ 2) τ) {t : ℝ}
    (ht : 0 < t) : 0 < x t :=
  pos_of_nonneg_of_hasDerivAt hx (hd t) ht fun h0 => by rw [h0]; norm_num

example (u x : ℝ → ℝ) (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (x t ^ 2 - 2 * u t) (Ici 0) t)
    (h0 : u 0 = 1) {t : ℝ} (ht : 0 ≤ t) : 0 < u t :=
  pos_of_neg_mul_le_hasDerivWithinAt (k := 2) hu
    (fun s _ => by nlinarith [sq_nonneg (x s)]) (by rw [h0]; norm_num) ht

end MathlibExtTest.Analysis.ODE.ScalarLinearPositivity
