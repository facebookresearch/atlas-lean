/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeTimeWeibullInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (k t c : ℝ) (pk : 0<k) (pt : 0<t) (zero : c+k*log t=0)
    (one : c+k*log (t+1)=log 2) (two : c+k*log (t+2)=log 3) : k=1 ∧ t=1 ∧ c=0 := by
  have a : 0<log 2 := log_pos (by norm_num)
  have b : 0<log 3-log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  apply (three_time_weibull_inverse 0 (log 2) (log 3-log 2) a b).2 k t c 1 1 0
  · refine ⟨pk,pt,zero,by linarith only [one],by linarith only [two]⟩
  · refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩; norm_num

example : ¬∃ k t c : ℝ,0<k ∧ 0<t ∧ c+k*log t=0 ∧ c+k*log (t+1)=1 ∧ c+k*log (t+2)=2 := by
  intro h; have v := (three_time_weibull_inverse 0 1 1 (by norm_num) (by norm_num)).1.mp
    (by norm_num at *; exact h); norm_num at v
