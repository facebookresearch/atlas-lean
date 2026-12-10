/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarLinearForcing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Tests for scalar linear equations with a nonnegative forcing

* `t ↦ 1 - e^{-t}` solves `y' = -y + 1` with `y(0) = 0`, and the first lemma gives its
  nonnegativity on `[0, T]`.
* `t ↦ e^{-t} + 1` solves the same equation with `y(0) = 2`, and the second lemma gives its
  positivity on `[0, T]`.
-/

namespace MathlibExtTest.Analysis.ODE.ScalarLinearForcing

open Set MathlibExt.Analysis.ODE.ScalarLinearForcing

private theorem hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_neg t).exp

example {T : ℝ} (hT : 0 ≤ T) : 0 ≤ 1 - Real.exp (-T) :=
  nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => 1 - Real.exp (-s)) (g := fun _ => -1)
    (h := fun _ => 1) (K := -1) hT
    (fun t _ => by convert (hasDerivAt_exp_neg t).const_sub 1 using 1; ring)
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (by simp)

example {T : ℝ} (hT : 0 ≤ T) : 0 < Real.exp (-T) + 1 :=
  pos_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => Real.exp (-s) + 1) (g := fun _ => -1)
    (h := fun _ => 1) (K := 1) hT
    (fun t _ => by convert (hasDerivAt_exp_neg t).add_const 1 using 1; ring)
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (by positivity)

end MathlibExtTest.Analysis.ODE.ScalarLinearForcing
