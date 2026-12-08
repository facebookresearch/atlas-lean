/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ThirdCuboidConjecture.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

open OpenConjectures.NumberTheory.ThirdCuboidConjecture

open Polynomial

example : (secondCuboidPolynomial 0 0).eval 2 = 1024 := by
  norm_num [secondCuboidPolynomial]
example : (secondCuboidPolynomial 1 2).eval 0 = -1024 := by
  norm_num [secondCuboidPolynomial]
example : (secondCuboidPolynomial 1 2).eval 1 = 4032 := by
  norm_num [secondCuboidPolynomial]
example : (thirdCuboidPolynomial 1 2 3).eval 0 = 1296 := by
  norm_num [thirdCuboidPolynomial]
example : (thirdCuboidPolynomial 1 2 3).eval 1 = -2800 := by
  norm_num [thirdCuboidPolynomial]
example : Int.gcd 6 (Int.gcd 10 15) = 1 := by decide
-- Joint coprimality does not mean all pairs are coprime.
example : Int.gcd 6 10 ≠ 1 := by decide
example (h : second_cuboid_polynomial_irreducible) :
    Irreducible (secondCuboidPolynomial 1 2) :=
  h 1 2 (by decide) (by decide) (by decide) (by decide)
example (h : third_cuboid_polynomial_irreducible) :
    Irreducible (thirdCuboidPolynomial 1 2 3) :=
  h 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- This admissible triple separates joint gcd from stronger pairwise coprimality.
example (h : third_cuboid_polynomial_irreducible) :
    Irreducible (thirdCuboidPolynomial 6 10 15) :=
  h 6 10 15 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- Evaluation at2 distinguishes coefficient placement and all even polynomial degrees.
example : (secondCuboidPolynomial 1 2).eval 2 = 122880 := by
  norm_num [secondCuboidPolynomial]
example : (thirdCuboidPolynomial 1 2 3).eval 2 = 57344 := by
  norm_num [thirdCuboidPolynomial]
