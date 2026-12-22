/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AsymmetricClipSpan
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real MeasureTheory in
example (x : ℝ) (hx : x∈Set.Ico (0:ℝ) 1) :
    let b := exp 1
    let tail := fun (r l : ℝ) => ∫ t in Set.Ioi (0:ℝ),t^2*exp (-(r*(t+l)))
    tail 1 1+tail b 0<tail 1 x+tail b (1-x) := by
  intro b tail
  have pb : 0<b := exp_pos _
  have z := (asymmetric_clip_span 1 b 1 (by norm_num) pb (by norm_num)).2.2 x ⟨hx.1,hx.2.le⟩
  have v : max 0 (min 1 (b*1/(1+b)+2*log (b/1)/(1+b)))=1 := by
    rw [div_one,show log b=1 from log_exp _,min_eq_left, max_eq_right (by norm_num)];
    rw [mul_one,←add_div]; apply (le_div_iff₀ (by positivity)).mpr; linarith
  rw [v] at z; have hi := lt_of_le_of_ne z.2.1 (fun e => hx.2.ne (z.2.2.mp e))
  simpa only [sub_self] using hi
