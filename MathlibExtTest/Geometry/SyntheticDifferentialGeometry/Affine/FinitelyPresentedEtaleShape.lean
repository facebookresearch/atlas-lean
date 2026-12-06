/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FinitelyPresentedEtaleShape
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FormallyEtaleRepresentableShape

/-!
# Consumer tests for the ambient shape isomorphism

In the product of the complex polynomial algebras truncated at successive powers of `X`,
single-support nilpotents have unbounded exponents. The complex conjugate scalar point of
the reduction nevertheless lifts, and evaluation at zero in the first factor reads `-I`.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev A := CommAlgCat.of ℝ ℂ
private abbrev truncationIdeal (n : ℕ) : Ideal (Polynomial ℂ) :=
  Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)}
private abbrev Factor (n : ℕ) := (Polynomial ℂ) ⧸ truncationIdeal n
private abbrev Product := (n : ℕ) → Factor n
private abbrev B := CommAlgCat.of ℝ Product
private abbrev Bred := (reductionFunctor ℝ).obj B
private abbrev Y := uliftYoneda.{0}.obj (op A)

local instance : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
local instance : Algebra.FinitePresentation ℝ ℂ :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

private def truncatedX (n : ℕ) : Factor n := Ideal.Quotient.mk (truncationIdeal n) Polynomial.X

private theorem truncatedX_pow (n : ℕ) : truncatedX n ^ (n + 1) = 0 := by
  unfold truncatedX
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem truncatedX_pow_ne (n : ℕ) : truncatedX n ^ n ≠ 0 := by
  intro h
  unfold truncatedX at h
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  have hz := Polynomial.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [Polynomial.coeff_X_pow_self] at hz
  exact one_ne_zero hz

private theorem nonnilpotent_nilradical : ¬ IsNilpotent (nilradical B) := by
  rintro ⟨n, hn⟩
  let a : Product := Pi.single n (truncatedX n)
  have ha : IsNilpotent a := by
    refine ⟨n + 1, funext fun j ↦ ?_⟩
    change (a j) ^ (n + 1) = 0
    dsimp only [a]
    by_cases h : j = n
    · subst j
      rw [Pi.single_eq_same]
      exact truncatedX_pow n
    · rw [Pi.single_eq_of_ne h, zero_pow (Nat.succ_ne_zero n)]
  have hx := Ideal.pow_mem_pow (mem_nilradical.mpr ha) n
  change a ^ n ∈ (nilradical B) ^ n at hx
  rw [hn] at hx
  have hzero : a ^ n = 0 := hx
  have h := congrFun hzero n
  change (a n) ^ n = 0 at h
  dsimp only [a] at h
  rw [Pi.single_eq_same] at h
  exact truncatedX_pow_ne n h

example : ¬ IsNilpotent (nilradical B) := nonnilpotent_nilradical

private def explicitLift : A ⟶ B := ofHom
  (AlgHom.pi fun n ↦ (IsScalarTower.toAlgHom ℝ ℂ (Factor n)).comp Complex.conjAe.toAlgHom)

private def reducedConjugation : A ⟶ Bred := ofHom
  ((IsScalarTower.toAlgHom ℝ ℂ (Product ⧸ nilradical Product)).comp Complex.conjAe.toAlgHom)

private def reducedPoint : (infinitesimalShape.obj Y).obj (op (op B)) :=
  ULift.up reducedConjugation.op

private theorem shape_explicitLift :
    (shapeUnit.app Y).app (op (op B)) (ULift.up explicitLift.op) = reducedPoint := by
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  rw [shapeUnit_yoneda_app_apply]
  exact CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)

private def evaluateZero : Factor 0 →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (truncationIdeal 0) (Polynomial.aeval (0 : ℂ)) (by
    have hz : truncationIdeal 0 ≤ RingHom.ker (Polynomial.aeval (0 : ℂ)).toRingHom := by
      apply Ideal.span_le.2
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      change Polynomial.aeval (0 : ℂ) (Polynomial.X ^ (0 + 1)) = 0
      rw [map_pow, Polynomial.aeval_X, pow_one]
    exact fun x hx ↦ hz hx)

private abbrev comparison := finitelyPresentedEtaleShapeUnitIso.{0} A

example :
    let lift := (comparison.inv.app (op (op B)) reducedPoint).down.unop
    evaluateZero (lift Complex.I 0) = -Complex.I := by
  have h : comparison.inv.app (op (op B)) reducedPoint = ULift.up explicitLift.op := by
    have h' := congrArg (fun k : Y ⟶ Y ↦ k.app (op (op B)) (ULift.up explicitLift.op))
      comparison.hom_inv_id
    change comparison.inv.app (op (op B))
      ((shapeUnit.app Y).app (op (op B)) (ULift.up explicitLift.op)) = _ at h'
    rw [shape_explicitLift] at h'
    exact h'
  dsimp only
  rw [h]
  change evaluateZero (algebraMap ℂ (Factor 0) (Complex.conjAe Complex.I)) = -Complex.I
  exact (evaluateZero.commutes _).trans Complex.conj_I

example : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
