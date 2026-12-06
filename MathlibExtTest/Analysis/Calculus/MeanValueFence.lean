/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.MeanValueFence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for `MathlibExt.Analysis.Calculus.MeanValueFence`
-/

namespace MathlibExtTest.Analysis.Calculus.MeanValueFence

-- `t ↦ exp (-t)` has a negative derivative, so it stays below its value `1` at `0`.
example (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 := by
  have h := le_apply_zero_of_deriv_nonpos_of_lt (q := fun s => Real.exp (-s))
    (q' := fun s => -Real.exp (-s)) (R := 2)
    (fun s _ => by simpa using (hasDerivAt_neg s).exp)
    (by norm_num) (fun s _ _ => (neg_nonpos.2 (Real.exp_pos _).le)) ht
  simpa using h

-- A decreasing linear function: `q = -t` with `R = 1`.
example (t : ℝ) (ht : 0 ≤ t) : -t ≤ 0 := by
  have h := le_apply_zero_of_deriv_nonpos_of_lt (q := fun s => -s) (q' := fun _ => -1) (R := 1)
    (fun s _ => hasDerivAt_neg s) (by norm_num) (fun _ _ _ => by norm_num) ht
  simpa using h

end MathlibExtTest.Analysis.Calculus.MeanValueFence
