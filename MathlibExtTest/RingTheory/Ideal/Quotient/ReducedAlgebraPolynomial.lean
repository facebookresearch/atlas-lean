/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraPolynomial

/-!
# Consumer tests for reduction of a polynomial algebra

A nonzero square-zero coefficient is lost, but ordinary coefficients at different
positive degrees survive. The inverse is tested at independently given monomials.
-/

noncomputable section

open CategoryTheory CommAlgCat Polynomial

private abbrev D := DualNumber ℤ
private abbrev A := CommAlgCat.of ℤ D
private abbrev P := (polynomialAlgFunctor ℤ).obj A
private abbrev Dred := D ⧸ nilradical D
private abbrev qA : D →ₐ[ℤ] Dred := ((reductionUnit ℤ).app A).hom
private abbrev qP : Polynomial D →ₐ[ℤ] (Polynomial D ⧸ nilradical (Polynomial D)) :=
  ((reductionUnit ℤ).app P).hom

private def epsilon : D := DualNumber.eps

private theorem epsilon_ne_zero : epsilon ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem qA_epsilon : qA epsilon = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

private def sample : Polynomial D := monomial 1 epsilon + monomial 2 2 + monomial 4 3
private def surviving : Polynomial Dred := monomial 2 2 + monomial 4 3

example : sample.coeff 1 = epsilon ∧ sample.coeff 1 ≠ 0 := by
  have h : sample.coeff 1 = epsilon := by simp [sample, coeff_monomial]
  exact ⟨h, h ▸ epsilon_ne_zero⟩

private theorem forward_sample : reductionPolynomialEquiv A (qP sample) = surviving := by
  change Polynomial.mapAlgHom qA sample = surviving
  unfold sample surviving
  simp only [map_add, Polynomial.mapAlgHom_monomial, qA_epsilon, monomial_zero_right, zero_add,
    map_ofNat]

private def readScalar : Dred →ₐ[ℤ] ℤ :=
  (reductionLift (ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ))).hom

example :
    let result := reductionPolynomialEquiv A (qP sample)
    result.coeff 1 = 0 ∧ readScalar (result.coeff 2) = 2 ∧ readScalar (result.coeff 4) = 3 := by
  dsimp only
  rw [forward_sample]
  have h₁ : surviving.coeff 1 = 0 := by
    change (monomial 2 (2 : Dred) + monomial 4 3).coeff 1 = 0
    rw [coeff_add, coeff_monomial, coeff_monomial]
    simp
  have h₂ : surviving.coeff 2 = 2 := by
    change (monomial 2 (2 : Dred) + monomial 4 3).coeff 2 = 2
    rw [coeff_add, coeff_monomial, coeff_monomial]
    simp
  have h₄ : surviving.coeff 4 = 3 := by
    change (monomial 2 (2 : Dred) + monomial 4 3).coeff 4 = 3
    rw [coeff_add, coeff_monomial, coeff_monomial]
    simp
  exact ⟨h₁, (congrArg readScalar h₂).trans (map_ofNat readScalar 2),
    (congrArg readScalar h₄).trans (map_ofNat readScalar 3)⟩

example : (reductionPolynomialEquiv A).symm surviving = qP sample := by
  have h : Polynomial.mapAlgHom qA sample = surviving := forward_sample
  exact (congrArg (reductionPolynomialEquiv A).symm h).symm.trans
    (reductionPolynomialEquiv_symm_map A sample)

example : (reductionPolynomialEquiv A).symm (monomial 5 (qA (7 + epsilon))) =
    qP (monomial 5 (7 + epsilon)) := by
  have h := reductionPolynomialEquiv_symm_map A (monomial 5 (7 + epsilon))
  change (reductionPolynomialEquiv A).symm (Polynomial.mapAlgHom qA (monomial 5 (7 + epsilon))) =
    qP (monomial 5 (7 + epsilon)) at h
  rwa [Polynomial.mapAlgHom_monomial] at h

example (x : Polynomial D ⧸ nilradical (Polynomial D)) :
    (reductionPolynomialEquiv A).symm (reductionPolynomialEquiv A x) = x :=
  (reductionPolynomialEquiv A).symm_apply_apply x

example (x : Polynomial Dred) :
    reductionPolynomialEquiv A ((reductionPolynomialEquiv A).symm x) = x :=
  (reductionPolynomialEquiv A).apply_symm_apply x

example :
    let f : A ⟶ CommAlgCat.of ℤ ℤ := ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ)
    (polynomialAlgFunctor ℤ ⋙ reductionFunctor ℤ).map f ≫
        (reductionPolynomialNatIso (R := ℤ)).hom.app (CommAlgCat.of ℤ ℤ) =
      (reductionPolynomialNatIso (R := ℤ)).hom.app A ≫
        (reductionFunctor ℤ ⋙ polynomialAlgFunctor ℤ).map f :=
  (reductionPolynomialNatIso (R := ℤ)).hom.naturality _
