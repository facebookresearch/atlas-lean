/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.PolyBound

/-! Checks for register bounds polynomial in the input length. -/

namespace Cslib.Complexity.LogReg.Tests

/-- `3 n² + 2 ^ (2 ⌈log₂ (n + 1)⌉)` is polynomially bounded. -/
example : PolynomiallyBounded fun n => 3 * n ^ 2 + 2 ^ (2 * Nat.clog 2 (n + 1)) :=
  ((PolynomiallyBounded.const 3).mul (PolynomiallyBounded.id.pow 2)).add
    (LogBound.pow 2
      ((LogBound.clog (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).mul_left 2))

/-- `n³` is below a register bound `2 ^ (c ⌊log₂ (n + 1)⌋ + c)`. -/
example : ∃ c, ∀ n, n ^ 3 ≤ 2 ^ (c * Nat.log 2 (n + 1) + c) :=
  (PolynomiallyBounded.id.pow 3).exists_le_two_pow_log

/-- `⌊log₂ (n + 1)⌋ + 5` has a logarithmic bound and is polynomially bounded. -/
example : PolynomiallyBounded fun n => Nat.log 2 (n + 1) + 5 :=
  (LogBound.add ⟨1, fun n => by omega⟩ (LogBound.const 5)).polynomiallyBounded

/-- The identity has a polynomial bound `2 ^ (k (⌊log₂ (n + 1)⌋ + 1))`. -/
example : ∃ k, ∀ n, n ≤ 2 ^ (k * (Nat.log 2 (n + 1) + 1)) :=
  polynomiallyBounded_iff_le_two_pow.1 PolynomiallyBounded.id

end Cslib.Complexity.LogReg.Tests

#print axioms Cslib.Complexity.LogReg.polynomiallyBounded_iff_le_two_pow
#print axioms Cslib.Complexity.LogReg.LogBound.clog
#print axioms Cslib.Complexity.LogReg.LogBound.pow
#print axioms Cslib.PolynomiallyBounded.exists_le_two_pow_log
