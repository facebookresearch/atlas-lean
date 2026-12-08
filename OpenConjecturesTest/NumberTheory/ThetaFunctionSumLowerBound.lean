/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ThetaFunctionSumLowerBound.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ThetaFunctionSumLowerBound

example : arithmeticParitySum 1 0 = 0 := by decide +kernel
example : arithmeticParitySum 1 1 = 0 := by decide +kernel
example : totalArithmeticParitySum 3 = 2 := by unfold totalArithmeticParitySum; decide +kernel
example : totalArithmeticParitySum 5 = 4 := by unfold totalArithmeticParitySum; decide +kernel
example : totalArithmeticParitySum 7 = 10 := by unfold totalArithmeticParitySum; decide +kernel
example : totalArithmeticParitySum 9 = 8 := by unfold totalArithmeticParitySum; decide +kernel
example : ¬ (9 : ℤ) < totalArithmeticParitySum 9 := by
  unfold totalArithmeticParitySum
  decide +kernel
example (h : prime_arithmetic_parity_sum_exceeds_modulus) :
    (7 : ℤ) < totalArithmeticParitySum 7 := h 7 (by decide) (by decide) (by decide)
example (h : prime_arithmetic_parity_sum_exceeds_modulus) (k : ℕ)
    (hp : k.Prime) (ho : Odd k) (hk : 5 < k) :
    (k : ℤ) < totalArithmeticParitySum k := h k hp ho hk
