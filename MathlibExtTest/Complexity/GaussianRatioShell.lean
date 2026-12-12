/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianRatioShell
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real intervalIntegral

example (b : ℝ) (hb : 1<b) :
    let a := √(2*log b/(b^2-1))
    (∫ x in 1..b,exp (-(x^2)/2))<(∫ x in a..b*a,exp (-(x^2)/2)) := by
  intro a; have th := gaussian_ratio_shell 0 b hb
  have low : a<1 := by simpa [a] using th.2.1
  obtain ⟨le,eq⟩ := th.2.2.2.1 1 zero_le_one
  have ne := fun h => low.ne' (by simpa [a] using eq.mp h)
  simpa [a] using le.lt_of_ne ne
