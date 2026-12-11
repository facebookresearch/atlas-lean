/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.PolynomialDifferenceOperator

open Polynomial MathlibExt.Combinatorics
open MathlibExt.Combinatorics.PolynomialDifferenceOperator

private noncomputable def multiplyByIndex : PolynomialDifferenceOperator ℚ 0 :=
  ⟨fun _ => X, X_ne_zero⟩

example (u : ℕ → ℚ) (n : ℕ) : multiplyByIndex.apply u n = n * u n := by
  simp [multiplyByIndex, PolynomialDifferenceOperator.apply]

example : multiplyByIndex.maxDegreeOffset = (1 : ℤ) := by
  simp [multiplyByIndex, maxDegreeOffset, degreeOffset, differenceCoeff]

example : multiplyByIndex.indicialPolynomial = 1 := by
  simp [multiplyByIndex, indicialPolynomial, maxDegreeOffset, degreeOffset, differenceCoeff]

private noncomputable def shiftMinusIdentity : PolynomialDifferenceOperator ℚ 1 where
  coeff i := if i.val = 0 then -1 else 1
  coeff_last_ne_zero := by simp

private lemma univ_fin_two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

example (u : ℕ → ℚ) (n : ℕ) : shiftMinusIdentity.apply u n = fwdDiff 1 u n := by
  simp [shiftMinusIdentity, PolynomialDifferenceOperator.apply, fwdDiff, univ_fin_two]
  ring

private lemma constantDifferenceCoeff : shiftMinusIdentity.differenceCoeff 0 = 0 := by
  simp [shiftMinusIdentity, differenceCoeff, univ_fin_two]

private lemma linearDifferenceCoeff : shiftMinusIdentity.differenceCoeff 1 = 1 := by
  simp [shiftMinusIdentity, differenceCoeff, univ_fin_two, Finset.filter_insert,
    Finset.filter_singleton]

private lemma zeroOffset : shiftMinusIdentity.degreeOffset 0 = ⊥ := by
  simp [degreeOffset, constantDifferenceCoeff]

private lemma negativeOffset : shiftMinusIdentity.degreeOffset 1 = ((-1 : ℤ) : WithBot ℤ) := by
  simp [degreeOffset, linearDifferenceCoeff]

private lemma maximalOffset : shiftMinusIdentity.maxDegreeOffset = ((-1 : ℤ) : WithBot ℤ) := by
  simp [maxDegreeOffset, univ_fin_two, zeroOffset, negativeOffset]

example : shiftMinusIdentity.indicialPolynomial = X := by
  simp [indicialPolynomial, Finset.sum_filter, univ_fin_two, zeroOffset, negativeOffset,
    maximalOffset, linearDifferenceCoeff]
