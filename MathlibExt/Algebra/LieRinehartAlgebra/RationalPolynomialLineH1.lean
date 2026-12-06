/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.LowDegreeCochain
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# First Lie–Rinehart cohomology of the rational polynomial line

A derivation of `ℚ[X]` is its value at `X` times the polynomial derivative.
An `ℚ[X]`-linear one-cochain is therefore determined by its value on the
polynomial derivative. Integrating that value gives a primitive for the
one-cochain under the anchor coboundary.
-/

public section

open Polynomial CategoryTheory.Limits
open scoped Polynomial

namespace LieRinehartCohomology

/-- The polynomial antiderivative over `ℚ` with zero constant coefficient sends
`a X^n` to `a/(n+1) X^(n+1)`. -/
@[expose] noncomputable def rationalPolynomialPrimitive (p : ℚ[X]) : ℚ[X] :=
  p.sum fun n a ↦ monomial (n + 1) (a / (n + 1 : ℚ))

/-- Differentiation of the rational polynomial primitive recovers the original polynomial. -/
@[simp] lemma derivative_rationalPolynomialPrimitive (p : ℚ[X]) :
    derivative (rationalPolynomialPrimitive p) = p := by
  calc
    derivative (rationalPolynomialPrimitive p) = p.sum (fun n a ↦ monomial n a) := by
      unfold rationalPolynomialPrimitive
      simp only [Polynomial.sum, derivative_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [derivative_monomial_succ, div_mul_cancel₀]
      exact ne_of_gt (by positivity)
    _ = p := sum_monomial_eq p

/-- Each derivation of the rational polynomial ring is its value at `X` times
Mathlib's polynomial derivative derivation. -/
lemma rationalLine_derivation_eq_smul (D : Derivation ℚ ℚ[X] ℚ[X]) :
    D = D X • Polynomial.derivative' := by
  apply Polynomial.derivation_ext
  change D X = D X • derivative X
  rw [derivative_X, smul_eq_mul, mul_one]

/-- A one-cochain on the full derivation algebra of the rational polynomial line takes
`D` to `D X` times its value on the polynomial derivative derivation. -/
lemma rationalLine_oneCochain_apply (α : OneCochain ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]))
    (D : Derivation ℚ ℚ[X] ℚ[X]) : α D = D X * α Polynomial.derivative' := by
  calc
    α D = α (D X • Polynomial.derivative') := congrArg α (rationalLine_derivation_eq_smul D)
    _ = _ := α.map_smul _ _

/-- The polynomial primitive of the coefficient of a one-cochain gives that one-cochain
under the actual degree-zero anchor coboundary. -/
lemma rationalLine_d₀₁_primitive (α : OneCochain ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) :
    d₀₁ ℚ (rationalPolynomialPrimitive (α Polynomial.derivative')) = α := by
  apply LinearMap.ext
  intro D
  rw [rationalLine_oneCochain_apply α D, d₀₁_apply]
  change D (rationalPolynomialPrimitive (α Polynomial.derivative')) = _
  conv_lhs => rw [rationalLine_derivation_eq_smul D]
  change D X * derivative (rationalPolynomialPrimitive (α Polynomial.derivative')) = _
  rw [derivative_rationalPolynomialPrimitive]

/-- First Lie–Rinehart cohomology of the full derivation algebra of `ℚ[X]`, with
coefficients in `ℚ[X]`, vanishes. In fact every one-cochain is a coboundary. -/
lemma isZero_rationalLineH1 : IsZero (lowDegreeH1 ℚ (A := ℚ[X]) (L := Derivation ℚ ℚ[X] ℚ[X])) :=
  (isZero_lowDegreeH1_iff ℚ).2 fun α _ ↦
    ⟨rationalPolynomialPrimitive (α Polynomial.derivative'), rationalLine_d₀₁_primitive α⟩

end LieRinehartCohomology
