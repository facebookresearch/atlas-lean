/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IndependentAffineTestSum
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X Y : Bool → ℝ) :=
  independent_affine_test_sum ⟨fun _ => 1 / 2, by simp⟩ ⟨fun _ => 1 / 2, by simp⟩
    (by intro; norm_num) (by intro; norm_num) X Y 2 4 (by norm_num) (by norm_num)
    ⟨1 / 3, by norm_num, by norm_num⟩
