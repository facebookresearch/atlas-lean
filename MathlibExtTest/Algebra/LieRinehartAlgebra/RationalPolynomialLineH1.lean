/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.RationalPolynomialLineH1

/-! The one-form `X dX` has primitive `X²/2` and zero first cohomology class. -/

open CategoryTheory LieRinehartCohomology Polynomial
open scoped Polynomial

noncomputable section

private abbrev P := ℚ[X]
private abbrev D := Derivation ℚ P P
private abbrev S := lowDegreeShortComplex ℚ (A := P) (L := D)

private def weighted : OneCochain P D := (X : P) • d₀₁ ℚ (X : P)

private lemma weighted_value : weighted Polynomial.derivative' = (X : P) := by
  change (X : P) * d₀₁ ℚ (L := D) (X : P) Polynomial.derivative' = _
  rw [d₀₁_apply]
  change X * derivative (X : P) = X
  rw [derivative_X, mul_one]

private def primitive : P := rationalPolynomialPrimitive (weighted Polynomial.derivative')

-- The computed primitive has quadratic coefficient 1/2 and zero constant coefficient.
example : primitive.coeff 2 = (1 / 2 : ℚ) ∧ primitive.coeff 0 = 0 := by
  unfold primitive
  rw [weighted_value, rationalPolynomialPrimitive, sum_X_index (by simp)]
  norm_num [coeff_monomial]

example : d₀₁ ℚ primitive = weighted := rationalLine_d₀₁_primitive weighted

private lemma weighted_closed : d₁₂ ℚ weighted = 0 := by
  rw [← rationalLine_d₀₁_primitive weighted]
  exact DFunLike.congr_fun (d₁₂_comp_d₀₁ ℚ (A := P) (L := D)) primitive

-- This is the actual native class of the closed representative in the short complex.
example : S.homologyπ (S.moduleCatCyclesIso.inv
    ⟨weighted, LinearMap.mem_ker.mpr weighted_closed⟩) = 0 := by
  let : Subsingleton S.homology := ModuleCat.subsingleton_of_isZero isZero_rationalLineH1
  exact Subsingleton.elim _ _
