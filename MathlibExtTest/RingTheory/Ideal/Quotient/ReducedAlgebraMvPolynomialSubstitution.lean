/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraMvPolynomialSubstitution

/-!
# Consumer tests for substitution and reduction

Substituting `X ↦ X² + 3Y` and `Y ↦ XY` into `2XY + εX` gives mixed terms with
coefficients `2` and `6`. The terms contributed by `εX` vanish under reduction.
-/

noncomputable section

open CategoryTheory CommAlgCat MvPolynomial

private abbrev D := DualNumber ℤ
private abbrev A := CommAlgCat.of ℤ D
private abbrev Dred := D ⧸ nilradical D
private abbrev M := MvPolynomial Bool D
private abbrev N := MvPolynomial Bool Dred
private abbrev P := CommAlgCat.of ℤ M
private abbrev qA : D →ₐ[ℤ] Dred := ((reductionUnit ℤ).app A).hom
private abbrev qP : M →ₐ[ℤ] (M ⧸ nilradical M) := ((reductionUnit ℤ).app P).hom
private def eps : D := DualNumber.eps

private theorem eps_nonzero : eps ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem coeff_eps : (qA : D →+* Dred) eps = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

private def replace : Bool → M
  | false => X false ^ 2 + 3 * X true
  | true => X false * X true

private def sample : M := 2 * X false * X true + C eps * X false
private def expected : N := 2 * (X false ^ 3 * X true) + 6 * (X false * X true ^ 2)
private def original : M →ₐ[ℤ] M := aevalTower (IsScalarTower.toAlgHom ℤ D M) replace
private def reduced : N →ₐ[ℤ] N := aevalTower (IsScalarTower.toAlgHom ℤ Dred N)
  (fun i ↦ mapAlgHom qA (replace i))

private def leftResult : N := reductionMvPolynomialEquiv Bool A
  (reductionMap (ofHom original) (qP sample))

private def rightResult : N := reduced (reductionMvPolynomialEquiv Bool A (qP sample))

private theorem substituted : original sample =
    2 * (X false ^ 3 * X true) + 6 * (X false * X true ^ 2) +
      C eps * (X false ^ 2 + 3 * X true) := by
  unfold original sample
  simp only [map_add, map_mul, map_ofNat, aevalTower_X, aevalTower_C]
  change 2 * replace false * replace true + C eps * replace false = _
  simp only [replace]
  ring

example : eval (fun i : Bool ↦ if i then 0 else 1) (original sample) = eps := by
  rw [substituted]
  simp

example : eval (fun i : Bool ↦ if i then 0 else 1) (original sample) ≠ 0 := by
  have h : eval (fun i : Bool ↦ if i then 0 else 1) (original sample) = eps := by
    rw [substituted]
    simp
  rw [h]
  exact eps_nonzero

private theorem left_expected : leftResult = expected := by
  change map (qA : D →+* Dred) (original sample) = expected
  rw [substituted]
  simp [expected, coeff_eps]

private theorem right_expected : rightResult = expected := by
  change reduced (map (qA : D →+* Dred) sample) = expected
  have hp : map (qA : D →+* Dred) sample = 2 * X false * X true := by
    simp [sample, coeff_eps]
  rw [hp]
  unfold reduced
  simp only [map_mul, map_ofNat, aevalTower_X, mapAlgHom_apply, replace, map_add, map_pow, map_X]
  unfold expected
  ring

example : leftResult = expected ∧ rightResult = expected := ⟨left_expected, right_expected⟩

example : leftResult = rightResult := by
  have h := reductionMvPolynomialEquiv_aevalTower (𝟙 A) replace
  exact congrArg (fun m : (M ⧸ nilradical M) →ₐ[ℤ] N ↦ m (qP sample)) h

private def x3y : Bool →₀ ℕ := Finsupp.single false 3 + Finsupp.single true 1
private def xy2 : Bool →₀ ℕ := Finsupp.single false 1 + Finsupp.single true 2

private theorem mixed_ne : x3y ≠ xy2 := by
  intro h
  have h' := congrArg (fun d : Bool →₀ ℕ ↦ d false) h
  simp [x3y, xy2] at h'

private theorem expected_monomials : expected = monomial x3y 2 + monomial xy2 6 := by
  have hX (i : Bool) : (X i : N) = monomial (Finsupp.single i 1) 1 := rfl
  unfold expected
  rw [X_pow_eq_monomial, X_pow_eq_monomial, hX, hX, monomial_mul_monomial,
    monomial_mul_monomial]
  rw [← map_ofNat (C : Dred →+* N) 2, ← map_ofNat (C : Dred →+* N) 6]
  simp [x3y, xy2, C_mul_monomial]

private def observe : Dred →ₐ[ℤ] ℤ :=
  (reductionLift (ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ))).hom

example : observe (leftResult.coeff x3y) = 2 ∧ observe (rightResult.coeff xy2) = 6 := by
  rw [left_expected, right_expected, expected_monomials]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_true,
    ite_eq_right mixed_ne, ite_eq_right mixed_ne.symm, add_zero, zero_add, map_ofNat, true_and]

example : eval (fun i : Bool ↦ if i then 0 else 1) leftResult = 0 := by
  rw [left_expected]
  simp [expected]
