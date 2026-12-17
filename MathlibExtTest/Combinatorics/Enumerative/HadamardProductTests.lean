/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.HadamardProduct

/-!
# Tests for the Hadamard product of multivariate formal power series

The coefficient formula; commutativity; the series with every coefficient `1` as a unit; the
products of the variables; and, in one variable, the geometric series with coefficients `2 ^ n`
and `3 ^ n`, whose Hadamard product has coefficients `6 ^ n`. The definition is the case of
complex series in `d` variables of `MvPowerSeries.mvHadamardProduct`.
-/

namespace MathlibExtTest.Combinatorics.HadamardProduct

open MathlibExt.Combinatorics

-- The coefficient at `r` is the product of the coefficients at `r`.
example (d : ℕ) (hd : 1 ≤ d) (F G : MvPowerSeries (Fin d) ℂ) (r : Fin d →₀ ℕ) :
    MvPowerSeries.coeff r (hadamardProduct d hd F G) =
      MvPowerSeries.coeff r F * MvPowerSeries.coeff r G := by
  simp

-- The Hadamard product is commutative.
example (d : ℕ) (hd : 1 ≤ d) (F G : MvPowerSeries (Fin d) ℂ) :
    hadamardProduct d hd F G = hadamardProduct d hd G F := by
  ext r
  simp [mul_comm]

-- The series with every coefficient `1` is a unit for the Hadamard product.
example (d : ℕ) (hd : 1 ≤ d) (F : MvPowerSeries (Fin d) ℂ) :
    hadamardProduct d hd F (fun _ => 1) = F := by
  ext r
  change MvPowerSeries.coeff r F * 1 = MvPowerSeries.coeff r F
  rw [mul_one]

-- Each variable is its own Hadamard square.
example (d : ℕ) (hd : 1 ≤ d) (i : Fin d) :
    hadamardProduct d hd (MvPowerSeries.X i) (MvPowerSeries.X i) = MvPowerSeries.X i := by
  ext r
  rw [coeff_hadamardProduct, MvPowerSeries.coeff_X]
  split_ifs <;> simp

-- Two different variables have Hadamard product `0`.
example : hadamardProduct 2 (by norm_num) (MvPowerSeries.X 0) (MvPowerSeries.X 1) = 0 := by
  ext r
  rw [coeff_hadamardProduct, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, map_zero]
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp at this
  by_cases h0 : r = Finsupp.single 0 1
  · simp [h0, h01]
  · simp [h0]

-- In one variable, the geometric series with coefficients `2 ^ n` and `3 ^ n` have Hadamard
-- product the geometric series with coefficients `6 ^ n`.
example :
    hadamardProduct 1 le_rfl (fun r => 2 ^ r 0) (fun r => 3 ^ r 0) = fun r => 6 ^ r 0 := by
  ext r
  change (2 : ℂ) ^ r 0 * 3 ^ r 0 = 6 ^ r 0
  rw [← mul_pow]
  norm_num

-- The page's definition is the general one, for complex series in `d` variables.
example (d : ℕ) (hd : 1 ≤ d) (F G : MvPowerSeries (Fin d) ℂ) :
    hadamardProduct d hd F G = MvPowerSeries.mvHadamardProduct F G :=
  rfl

end MathlibExtTest.Combinatorics.HadamardProduct
