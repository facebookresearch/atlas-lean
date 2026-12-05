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

/-!
# Tests for positive solutions of scalar linear equations

* `t ↦ e^{-t}` solves `d' = -d`, and the lemma gives its positivity on `[0, ∞)`.
* A solution of `d' = (1 - y(t) / (1 + d)) d` with `y` continuous and `d(0) > 0` stays positive:
  the coefficient is singular where `d = -1`, which a nonnegative solution never reaches.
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

end MathlibExtTest.Analysis.ODE.ScalarLinearPositivity
