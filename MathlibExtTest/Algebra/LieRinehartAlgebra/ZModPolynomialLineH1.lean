/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.ZModPolynomialLineH1

/-! In characteristic three, `X dX` is exact but `X² dX` is not. -/

open CategoryTheory Polynomial LieRinehartCohomology
open scoped Polynomial

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev P := (ZMod 3)[X]
private abbrev D := Derivation (ZMod 3) P P
private abbrev S := lowDegreeShortComplex (ZMod 3) (A := P) (L := D)

private def weighted (g : P) : OneCochain P D := g • d₀₁ (ZMod 3) (X : P)

private lemma weighted_value (g : P) : weighted g Polynomial.derivative' = g := by
  change g * d₀₁ (ZMod 3) (L := D) (X : P) Polynomial.derivative' = g
  rw [d₀₁_apply]
  change g * derivative (X : P) = g
  rw [derivative_X, mul_one]

private lemma exact_coefficients (n : ℕ) (hn : 3 ∣ n + 1) : (X : P).coeff n = 0 := by
  rw [coeff_X]
  split
  · rename_i h
    subst n
    norm_num at hn
  · rfl

example :
    (ZModPolynomialLine.primitive 3 (weighted (X : P) Polynomial.derivative')).coeff 2 = 2 := by
  rw [weighted_value, ZModPolynomialLine.primitive, sum_X_index (by simp)]
  rw [show (1 + 1 : ℕ) = 2 from rfl, coeff_monomial, Finsupp.single_eq_same, Nat.cast_one]
  apply (div_eq_iff (show (1 + 1 : ZMod 3) ≠ 0 by decide)).2
  decide

example : d₀₁ (ZMod 3) (ZModPolynomialLine.primitive 3 (X : P)) = weighted (X : P) := by
  have h : ∀ n, 3 ∣ n + 1 → (weighted (X : P) Polynomial.derivative').coeff n = 0 := by
    rw [weighted_value]
    exact exact_coefficients
  have he := ZModPolynomialLine.d₀₁_primitive 3 (weighted (X : P)) h
  rwa [weighted_value] at he

example : S.homologyπ (S.moduleCatCyclesIso.inv
    ⟨weighted (X : P), LinearMap.mem_ker.mpr (ZModPolynomialLine.closed 3 _)⟩) = 0 := by
  change ZModPolynomialLine.cochainClass 3 (weighted (X : P)) = 0
  rw [ZModPolynomialLine.cochainClass_eq_zero_iff, weighted_value]
  exact exact_coefficients

private def nonexact : OneCochain P D := weighted ((X : P) ^ 2)

example : (nonexact Polynomial.derivative').coeff 2 = 1 := by
  unfold nonexact
  rw [weighted_value, coeff_X_pow]
  simp

example : S.homologyπ (S.moduleCatCyclesIso.inv
    ⟨nonexact, LinearMap.mem_ker.mpr (ZModPolynomialLine.closed 3 nonexact)⟩) ≠ 0 := by
  change ZModPolynomialLine.cochainClass 3 nonexact ≠ 0
  apply ZModPolynomialLine.cochainClass_ne_zero_of_coeff
  change (weighted ((X : P) ^ 2) Polynomial.derivative').coeff 2 ≠ 0
  rw [weighted_value, coeff_X_pow]
  simp
