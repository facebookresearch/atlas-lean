/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPolynomial.LaurentCoeff
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for Laurent coefficients of multivariate polynomials
-/

open MvPolynomial

-- Laurent coefficients: at a natural exponent vector they are coefficients, and every vector with
-- a negative entry gets `0`.
example : laurentCoeff (fun v => ((Finsupp.single 0 1 : Fin 2 →₀ ℕ) v : ℤ))
    (X 0 : MvPolynomial (Fin 2) ℚ) = 1 := by
  rw [laurentCoeff_natCast]
  simp [coeff_X]

example (p : MvPolynomial (Fin 2) ℚ) : laurentCoeff ![-1, 2] p = 0 :=
  laurentCoeff_of_not_nonneg (fun h => by simpa using h 0) p

-- Multiplying by `x₀` shifts the Laurent coefficients by the exponent vector of `x₀`.
example (a : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℚ) :
    laurentCoeff (a + fun v => ((Finsupp.single 0 1 : Fin 2 →₀ ℕ) v : ℤ))
      (monomial (Finsupp.single 0 1) 1 * p) = laurentCoeff a p :=
  laurentCoeff_monomial_mul a _ p
