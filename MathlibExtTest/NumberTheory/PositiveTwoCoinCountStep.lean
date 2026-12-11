/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PositiveTwoCoinCountStep

open MetaMathlibExt

example : Nat.card {z : ℤ × ℤ // 0 < z.1 ∧ 0 < z.2 ∧ 2*z.1+3*z.2=12} = 1 :=
  (positive_two_coin_count_step (a := 2) (b := 3) (by decide) (by decide) (by decide)).2.1
    2 (by decide)
