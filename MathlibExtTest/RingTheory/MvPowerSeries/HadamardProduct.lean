/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPowerSeries.HadamardProduct

/-!
# Tests for the Hadamard product of multivariate formal power series

With no variables it is the ordinary product, here with natural-number coefficients; in infinitely
many variables, with integer coefficients, each variable is its own Hadamard square.
-/

open MvPowerSeries

-- With no variables, the Hadamard product is the ordinary product: both multiply the constant
-- terms. The coefficients lie in the semiring `ℕ`, which is not a ring.
example (F G : MvPowerSeries (Fin 0) ℕ) : mvHadamardProduct F G = F * G := by
  ext r
  obtain rfl : r = 0 := Subsingleton.elim r 0
  simp [coeff_mul]

-- In infinitely many variables, indexed by `ℕ`, with integer coefficients, each variable is its
-- own Hadamard square.
example (i : ℕ) :
    mvHadamardProduct (X i : MvPowerSeries ℕ ℤ) (X i) = X i := by
  ext r
  rw [coeff_mvHadamardProduct, coeff_X]
  split_ifs <;> simp
