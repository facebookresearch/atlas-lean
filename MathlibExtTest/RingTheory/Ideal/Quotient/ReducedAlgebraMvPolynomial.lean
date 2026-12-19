/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraMvPolynomial

/-!
# Consumer tests for multivariate polynomial reduction

Over the integer dual numbers, the coefficient of a mixed monomial is nonzero before
reduction and zero afterward. Two distinct pure monomials retain their ordinary coefficients.
-/

noncomputable section

open CommAlgCat MvPolynomial

private abbrev D := DualNumber ℤ
private abbrev A := CommAlgCat.of ℤ D
private abbrev M := MvPolynomial Bool D
private abbrev P := CommAlgCat.of ℤ M
private abbrev Dred := D ⧸ nilradical D
private abbrev qA : D →ₐ[ℤ] Dred := ((reductionUnit ℤ).app A).hom
private abbrev qP : M →ₐ[ℤ] (M ⧸ nilradical M) := ((reductionUnit ℤ).app P).hom
private abbrev Mred := MvPolynomial Bool Dred

private def eps : D := DualNumber.eps
private def xDegree : Bool →₀ ℕ := Finsupp.single false 1
private def yDegree : Bool →₀ ℕ := Finsupp.single true 1
private def mixed : Bool →₀ ℕ := Finsupp.single false 2 + Finsupp.single true 1

example : mixed false = 2 ∧ mixed true = 1 := by simp [mixed]

private theorem x_ne_y : xDegree ≠ yDegree := by
  intro h
  have h' := congrArg (fun d : Bool →₀ ℕ ↦ d false) h
  simp [xDegree, yDegree] at h'

private theorem x_ne_mixed : xDegree ≠ mixed := by
  intro h
  have h' := congrArg (fun d : Bool →₀ ℕ ↦ d true) h
  simp [xDegree, mixed] at h'

private theorem y_ne_mixed : yDegree ≠ mixed := by
  intro h
  have h' := congrArg (fun d : Bool →₀ ℕ ↦ d false) h
  simp [yDegree, mixed] at h'

private def sample : M := monomial xDegree 2 + monomial yDegree 3 + monomial mixed eps
private def target : Mred := monomial xDegree 2 + monomial yDegree 3

private theorem qA_eps : qA eps = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

private theorem sample_mixed : sample.coeff mixed = eps := by
  unfold sample
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    ite_eq_right x_ne_mixed, ite_eq_right y_ne_mixed, ite_true, zero_add]

example : sample.coeff mixed ≠ 0 := by
  rw [sample_mixed]
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

example : (reductionMvPolynomialEquiv Bool A (qP sample)).coeff mixed = 0 :=
  (reductionMvPolynomialEquiv_coeff Bool A sample mixed).trans
    ((congrArg qA sample_mixed).trans qA_eps)

private theorem forward : reductionMvPolynomialEquiv Bool A (qP sample) = target := by
  change mapAlgHom qA sample = target
  unfold sample target
  simp only [mapAlgHom_apply, map_add, map_monomial, map_ofNat]
  rw [show (qA : D →+* Dred) eps = 0 from qA_eps, monomial_zero, add_zero]

private def observe : Dred →ₐ[ℤ] ℤ :=
  (reductionLift (ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ))).hom

example :
    let result := reductionMvPolynomialEquiv Bool A (qP sample)
    observe (result.coeff xDegree) = 2 ∧ observe (result.coeff yDegree) = 3 := by
  dsimp only
  rw [forward]
  have hx : target.coeff xDegree = 2 := by
    unfold target
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      ite_true, ite_eq_right x_ne_y.symm, add_zero]
  have hy : target.coeff yDegree = 3 := by
    unfold target
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      ite_true, ite_eq_right x_ne_y, zero_add]
  exact ⟨(congrArg observe hx).trans (map_ofNat observe 2),
    (congrArg observe hy).trans (map_ofNat observe 3)⟩

example : (reductionMvPolynomialEquiv Bool A).symm target = qP sample := by
  have h : mapAlgHom qA sample = target := forward
  exact (congrArg (reductionMvPolynomialEquiv Bool A).symm h).symm.trans
    (reductionMvPolynomialEquiv_symm_map Bool A sample)

example : (reductionMvPolynomialEquiv Bool A).symm (monomial mixed (qA (7 + eps))) =
    qP (monomial mixed (7 + eps)) :=
  reductionMvPolynomialEquiv_symm_monomial Bool A mixed (7 + eps)

example (x : M ⧸ nilradical M) :
    (reductionMvPolynomialEquiv Bool A).symm (reductionMvPolynomialEquiv Bool A x) = x :=
  (reductionMvPolynomialEquiv Bool A).symm_apply_apply x

example (y : Mred) :
    reductionMvPolynomialEquiv Bool A ((reductionMvPolynomialEquiv Bool A).symm y) = y :=
  (reductionMvPolynomialEquiv Bool A).apply_symm_apply y
