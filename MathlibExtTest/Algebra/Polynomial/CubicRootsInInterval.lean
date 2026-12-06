/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.CubicRootsInInterval
import Mathlib.Tactic.NormNum

/-!
# Tests for roots of a real cubic from its signs at two points

* `-(x - 1) (x - 2) (x + 1) = -x³ + 2 x² + x - 2` is negative at `0`, and its positive roots are
  `1` and `2` only.
* `-(x - 1) (x - 2) (x - 3) = -x³ + 6 x² - 11 x + 6` is positive at `0` and negative at `4`, so
  its roots in `(0, 4)`, counted with multiplicity, number one or three.
-/

open Polynomial MathlibExt.Algebra.Polynomial.CubicRootsInInterval

namespace MathlibExtTest.Algebra.Polynomial.CubicRootsInInterval

example {x : ℝ} (hx : 0 < x) (h : -1 * x ^ 3 + 2 * x ^ 2 + 1 * x + -2 = 0) : x = 1 ∨ x = 2 :=
  eq_or_eq_of_two_pos_roots (by norm_num) (by norm_num) one_pos two_pos (by norm_num)
    (by norm_num) (by norm_num) hx h

example :
    ((C (-1 : ℝ) * X ^ 3 + C 6 * X ^ 2 + C (-11) * X + C 6).roots.filter
        (fun x => 0 < x ∧ x < 4)).card = 1 ∨
      ((C (-1 : ℝ) * X ^ 3 + C 6 * X ^ 2 + C (-11) * X + C 6).roots.filter
        (fun x => 0 < x ∧ x < 4)).card = 3 :=
  card_roots_filter_eq_one_or_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.Algebra.Polynomial.CubicRootsInInterval
