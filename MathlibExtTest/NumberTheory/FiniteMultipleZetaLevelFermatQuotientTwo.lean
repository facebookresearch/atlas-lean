/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Choose.Basic
import MathlibExt.NumberTheory.DelannoyHarmonicCongruence
import MathlibExt.NumberTheory.FiniteMultipleZetaLevelFermatQuotientTwo

open Finset

private def intervalSum (p N : ℕ) : ZMod p :=
  ∑ j ∈ (range N).filter (fun j => 2 * j < N),
    ∑ m ∈ (Ioo 0 p).filter
      (fun m => 2 * j * p < 2 * N * m ∧ 2 * N * m < (2 * j + 1) * p), (m : ZMod p)⁻¹

private def quotientTerm (p N : ℕ) : ZMod p :=
  ((N + 1 : ℕ) : ZMod p) * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p)

-- Compute the two sides separately at the smallest odd prime and level.
example : quotientTerm 3 1 = 2 ∧ -intervalSum 3 1 = 2 := by decide +kernel

-- Odd and even levels can pick different numbers of residues, including none.
example : quotientTerm 7 2 = 6 ∧ -intervalSum 7 2 = 6 := by decide +kernel
example : quotientTerm 7 3 = 1 ∧ -intervalSum 7 3 = 1 := by decide +kernel
example : quotientTerm 7 6 = 0 ∧ -intervalSum 7 6 = 0 := by decide +kernel

-- No `N < p` assumption: here the only contributing pair is `(j, m) = (1, 1)`.
example : quotientTerm 7 9 = 6 ∧ -intervalSum 7 9 = 6 := by decide +kernel

-- The reduced lower-half sum agrees with the interval sum at `N = 9`.
example : intervalSum 7 9 =
    ∑ m ∈ ((Ioo (0 : ℕ) 7).filter (fun m => 2 * m < 7)).filter (fun m => 2 * (9 * m % 7) < 7),
      (m : ZMod 7)⁻¹ := by decide +kernel

-- The half-harmonic congruence at `p = 7`.
example : (∑ m ∈ (Ioo (0 : ℕ) 7).filter (fun m => 2 * m < 7), (m : ZMod 7)⁻¹) =
    -(2 : ZMod 7) * (((2 ^ (7 - 1) - 1) / 7 : ℕ) : ZMod 7) := by decide +kernel

example : quotientTerm 7 9 = -intervalSum 7 9 :=
  MetaMathlibExt.fermatQuotient_two_mul_eq_neg_sum (p := 7) (N := 9)
    (by decide) (by decide) (by decide) (by decide)

-- Compute both signs of the binomial congruence independently in `ZMod 7`.
example : (-1 : ZMod 7) ^ 1 * ((Nat.choose 7 2 / 7 : ℕ) : ZMod 7) = (2 : ZMod 7)⁻¹ ∧
    (-1 : ZMod 7) ^ 2 * ((Nat.choose 7 3 / 7 : ℕ) : ZMod 7) = (3 : ZMod 7)⁻¹ := by decide +kernel
example : (-1 : ZMod 7) ^ 1 * ((Nat.choose 7 2 / 7 : ℕ) : ZMod 7) = (2 : ZMod 7)⁻¹ :=
  MathlibExt.NumberTheory.DelannoyTriangleWanted.signed_binomialQuotient_mod 7
    (by decide) (j := 1) (by decide)
