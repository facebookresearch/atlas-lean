/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExclusiveHitFourExposures
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (X Y E : ℝ) (x : 1 < X) (y : 1 < Y) (p : 0 < E) (ne : X ≠ Y) :
    let r := fun n : ℕ => E*(X^n-1)/(Y^n-1)
    r 1=6 → r 2=12 → r 3=504/19 → r 4=816/13 → X=4 ∧ Y=3/2 ∧ E=1 := by
  intro r a b c d
  apply (exclusive_hit_four_exposures X Y E 4 (3/2) 1 x y (by norm_num) (by norm_num) p
    (by norm_num) ne).1.mp
  intro n l h; interval_cases n <;> change r _=_ <;> norm_num [a,b,c,d]
