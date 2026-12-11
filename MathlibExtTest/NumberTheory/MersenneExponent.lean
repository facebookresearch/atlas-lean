/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.MersenneExponent

example : ¬ 2 ∣ 2 ^ 2 - 1 := Nat.not_dvd_two_pow_self_sub_one (by decide)

example : ¬ 9 ∣ 2 ^ 9 - 1 := Nat.not_dvd_two_pow_self_sub_one (by decide)

example : 1 ∣ 2 ^ 1 - 1 := by decide
