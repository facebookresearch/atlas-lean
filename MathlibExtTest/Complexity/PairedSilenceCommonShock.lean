/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairedSilenceCommonShock
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (x y z a b h : ℝ) (px : x ∈ Set.Ioo (0 : ℝ) 1) (py : y ∈ Set.Ioo (0 : ℝ) 1)
    (l : x*y≤z) (u : z≤min x y) (pa : 0 < a) (pb : 0 < b) (ph : 0 < h)
    (obs : (a*(1-x),b*(1-y),h*(1-x-y+z))=(2/5,1/5,1/8) ∧
      (a*(1-x^2),b*(1-y^2),h*(1-x^2-y^2+z^2))=(3/5,1/3,23/96)) :
    x=1/2 ∧ y=2/3 ∧ z=5/12 ∧ a=4/5 ∧ b=3/5 ∧ h=1/2 := by
  have f := paired_silence_common_shock x y z a b h (1/2) (2/3) (5/12) (4/5) (3/5) (1/2)
    px py (by norm_num) (by norm_num) l u (by norm_num) (by norm_num) pa pb ph
  apply f.mp; constructor
  · convert obs.1 using 1 <;> norm_num
  · convert obs.2 using 1; norm_num
