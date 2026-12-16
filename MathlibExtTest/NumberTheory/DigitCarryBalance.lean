/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DigitCarryBalance

example : Nat.digitCarryCount 10 999 1 = 3 := by decide +kernel

#print axioms Nat.sum_digits_add_carries
#print axioms Nat.sum_digits_add_le

example : (Nat.digits 10 (19 * 19)).sum ≤ (Nat.digits 10 19).sum ^ 2 := by
  simpa only [pow_two] using Nat.sum_digits_mul_le (by decide : 1 < 10) 19 19

#print axioms Nat.sum_digits_mul_le
