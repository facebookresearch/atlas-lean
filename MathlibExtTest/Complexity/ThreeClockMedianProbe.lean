/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeClockMedianProbe
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate the four possible survivor patterns for which at least two clocks
-- are still running, and check that the third tick separates the ambiguous pair.
example :
    let alive := fun (a b c : ℚ) (n : ℕ) =>
      a^n*b^n*(1-c^n)+a^n*(1-b^n)*c^n+(1-a^n)*b^n*c^n+a^n*b^n*c^n
    (∀ a b c n,alive a b c n=(a*b)^n+(a*c)^n+(b*c)^n-2*(a*b*c)^n) ∧
      alive (1/2) (4/7) (6/7) 3≠alive (1/2) (5/7) (5/7) 3 := by
  intro alive; constructor
  · intro a b c n; simp only [alive,mul_pow]; ring
  · norm_num [alive]
