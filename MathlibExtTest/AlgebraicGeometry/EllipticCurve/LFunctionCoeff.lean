/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.LFunctionCoeff

open WeierstrassCurve

#check @WeierstrassCurve.isMultiplicative_LFunction
#check @WeierstrassCurve.LFunction_apply_prime_pow_add_two_of_hasGoodReduction
#check @WeierstrassCurve.LFunction_apply_prime_pow_of_not_hasGoodReduction

/-- The L-function of a Weierstrass curve over `ℚ` has value `1` at `1`, and is multiplicative on
the coprime pair `(4, 9)`. -/
example (E : WeierstrassCurve ℚ) :
    E.LFunction 1 = 1 ∧ E.LFunction 36 = E.LFunction 4 * E.LFunction 9 := by
  refine ⟨(isMultiplicative_LFunction E).map_one, ?_⟩
  exact (isMultiplicative_LFunction E).map_mul_of_coprime (m := 4) (n := 9) (by norm_num)

/-- At a prime `p` of good reduction, `a(p²) = a(p)² - p`. -/
example (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (h : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) :
    E.LFunction (p ^ 2) = E.LFunction p ^ 2 - p := by
  have h0 := LFunction_apply_prime_pow_add_two_of_hasGoodReduction E p h 0
  rw [zero_add, zero_add, pow_one, pow_zero, (isMultiplicative_LFunction E).map_one,
    mul_one] at h0
  rw [h0, sq]

/-- At a prime `p` of bad reduction, `a(p³) = a(p)³`. -/
example (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (h : ¬ ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) :
    E.LFunction (p ^ 3) = E.LFunction p ^ 3 :=
  LFunction_apply_prime_pow_of_not_hasGoodReduction E p h 3

/-- Multiplicativity holds over any number field, here a field `K` with `[NumberField K]`. -/
example {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (m n : ℕ)
    (hmn : m.Coprime n) : W.LFunction (m * n) = W.LFunction m * W.LFunction n :=
  (isMultiplicative_LFunction W).map_mul_of_coprime hmn
