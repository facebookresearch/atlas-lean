/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BurnInDiscoveryUrn
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (j : ℕ) :
    let Y := fun (k n a d : ℝ) => d*(k-n-j)*a/(k*a+n+j)
    let odds := fun (a t : ℝ) => ((a+2)/t)/((a+1)/t)
    Y 8 2 2 (3/4)=Y 9 3 (5/3) (9/10) ∧ odds 2 18=4/3 ∧ odds (5/3) 18=11/8 := by
  intro Y odds; dsimp only [Y,odds]; constructor
  · congr 1 <;> ring
  · norm_num
