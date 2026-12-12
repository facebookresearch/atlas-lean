/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyOrThreeSizes
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (r f g : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hf : 0≤f) (fg : f<g) (hg : g≤1)
    (a : g-(g-f)*r^1=1/2) (b : g-(g-f)*r^2=5/8) (c : g-(g-f)*r^3=11/16) :
    r=1/2 ∧ f=1/4 ∧ g=3/4 := by
  have z := (noisy_or_three_sizes 1 1 (by decide) (1/2) (5/8) (11/16)
    (by norm_num) (by norm_num)).2.2 r f g ⟨hr,hf,fg,hg,a,b,c⟩
  norm_num at z; exact z
