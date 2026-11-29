/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.FieldInvariantSkyscraperInverseSheaf
public import MathlibExt.AlgebraicGeometry.Sites.CanonicalPointClosureJoin
public import MathlibExt.FieldTheory.Galois.UnitsContinuousModule
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.FinitePresentation
public meta import Mathlib.Tactic.NormNum

/-!
# Nonconstant invariant sections and closure comparison

Over the real field, the finite étale complex algebra has identity and conjugation points.
The unit-valued equivariant function evaluating an embedding at `I` takes values `I` and
`-I`. It therefore gives a nonzero section of the invariant-skyscraper sheaf with genuinely
nontrivial coefficient action. Squaring the unit coefficients sends its identity value to
`-1`. The coefficient carrier is lifted to universe one while the fields remain in zero.

The closure-point map induced by conjugation takes the identity point to the conjugate
point. The canonical residue-closure comparison also retains the real element `3`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.InvariantSkyscraperConjugation

private instance : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex

private instance : IsGalois ℝ ℂ := inferInstance
private instance : IsSepClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
private instance : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation :=
    (Algebra.FinitePresentation.of_finiteType (R := ℝ) (A := ℂ)).mp inferInstance

private abbrev M := GaloisUnits.moduleObj.{0, 0, 1} ℝ ℂ
private abbrev A := CommAlgCat.FiniteEtale.of ℝ ℂ
private abbrev U := (fieldFiniteEtaleToEtale ℝ).obj (op A)
private abbrev conjugation : Gal(ℂ/ℝ) := Complex.conjAe
private def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private def unitValues :
    (ℂ →ₐ[ℝ] ℂ) →[Gal(ℂ/ℝ)] DiscreteAbelianAction.underlying M where
  toFun ξ := GaloisUnits.up.{0, 0, 1} ℝ ℂ (Units.map ξ.toMonoidHom unitI)
  map_smul' g ξ := by
    apply ULift.ext
    apply Units.ext
    rfl

private abbrev E := fieldInvariantFiniteEtaleSectionsEquiv.{0, 1} ℝ ℂ M (op A)
private def sectionI := E.symm unitValues

private lemma identity_value :
    (GaloisUnits.down ℝ ℂ (E sectionI (AlgHom.id ℝ ℂ))).val = Complex.I := by
  exact congrArg (fun f => (GaloisUnits.down ℝ ℂ (f (AlgHom.id ℝ ℂ))).val)
    (E.apply_symm_apply unitValues)

private lemma conjugation_value :
    (GaloisUnits.down ℝ ℂ (E sectionI conjugation.toAlgHom)).val = -Complex.I := by
  have h : (GaloisUnits.down ℝ ℂ (E sectionI conjugation.toAlgHom)).val =
      conjugation Complex.I :=
    congrArg (fun f => (GaloisUnits.down ℝ ℂ (f conjugation.toAlgHom)).val)
    (E.apply_symm_apply unitValues)
  exact h.trans Complex.conj_I

example : (GaloisUnits.down ℝ ℂ (E sectionI (AlgHom.id ℝ ℂ))).val = Complex.I :=
  identity_value

example : (GaloisUnits.down ℝ ℂ (E sectionI conjugation.toAlgHom)).val = -Complex.I :=
  conjugation_value

example : E sectionI (AlgHom.id ℝ ℂ) ≠ E sectionI conjugation.toAlgHom := by
  intro h
  have hv := congrArg (fun x => (GaloisUnits.down ℝ ℂ x).val) h
  rw [identity_value, conjugation_value] at hv
  have hi := congrArg Complex.im hv
  norm_num at hi

example : sectionI ≠ 0 := by
  intro h
  have hv := identity_value
  rw [h, map_zero] at hv
  have hi := congrArg Complex.im hv
  change (0 : ℝ) = 1 at hi
  norm_num at hi

private def squareCoefficient : M ⟶ M :=
  DiscreteAbelianAction.ofAddHom
    ⟨(2 : ℕ) • AddMonoidHom.id _, fun g x => by
      change (2 : ℕ) • (g • x) = g • ((2 : ℕ) • x)
      simpa only [two_nsmul] using (smul_add g x x).symm⟩

example :
    (GaloisUnits.down ℝ ℂ
      (E (((fieldInvariantSkyscraperInverseSheaf.{0, 1} ℝ ℂ).map squareCoefficient).hom.app
        (op U) sectionI) (AlgHom.id ℝ ℂ))).val = -1 := by
  have hE : E sectionI (AlgHom.id ℝ ℂ) = unitValues (AlgHom.id ℝ ℂ) :=
    congrArg (fun f => f (AlgHom.id ℝ ℂ)) (E.apply_symm_apply unitValues)
  have hm :
      E (((fieldInvariantSkyscraperInverseSheaf.{0, 1} ℝ ℂ).map squareCoefficient).hom.app
        (op U) sectionI) (AlgHom.id ℝ ℂ) =
      DiscreteAbelianAction.homToAdd squareCoefficient (E sectionI (AlgHom.id ℝ ℂ)) :=
    fieldInvariantFiniteEtaleSectionsEquiv_map.{0, 1} ℝ ℂ squareCoefficient
      (op A) sectionI (AlgHom.id ℝ ℂ)
  have h := hm.trans (congrArg (DiscreteAbelianAction.homToAdd squareCoefficient) hE)
  have hv := congrArg
    (fun x : DiscreteAbelianAction.underlying M => (GaloisUnits.down ℝ ℂ x).val) h
  have hpow :
      (GaloisUnits.down ℝ ℂ (DiscreteAbelianAction.homToAdd squareCoefficient
        (unitValues (AlgHom.id ℝ ℂ)))).val = -1 := by
    change Complex.I ^ 2 = -1
    exact Complex.I_sq
  exact hv.trans hpow

private abbrev identityPoint :=
  (fieldFiniteEtaleFiberEquiv ℝ ℂ (op A)).symm (AlgHom.id ℝ ℂ)
private abbrev conjugatePoint :=
  (fieldFiniteEtaleFiberEquiv ℝ ℂ (op A)).symm conjugation.toAlgHom

example :
    ((fieldClosurePointHom ℝ ℂ ℂ conjugation.toAlgHom).hom.app U) identityPoint =
      conjugatePoint := by
  apply Over.OverMorphism.ext
  refine (fieldClosurePointHom_app_left ℝ ℂ ℂ conjugation.toAlgHom U identityPoint).trans ?_
  change Spec.map (CommRingCat.ofHom conjugation.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (AlgHom.id ℝ ℂ).toRingHom) =
    Spec.map (CommRingCat.ofHom conjugation.toRingHom)
  have hi : CommRingCat.ofHom (AlgHom.id ℝ ℂ).toRingHom = 𝟙 (CommRingCat.of ℂ) := by
    ext a
    rfl
  have hs : Spec.map (CommRingCat.ofHom (AlgHom.id ℝ ℂ).toRingHom) =
      𝟙 (Spec (.of ℂ)) :=
    (congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => Spec.map f) hi).trans
      (Spec.map_id (CommRingCat.of ℂ))
  exact (congrArg (fun f : Spec (.of ℂ) ⟶ Spec (.of ℂ) =>
    Spec.map (CommRingCat.ofHom conjugation.toRingHom) ≫ f) hs).trans
      (Category.comp_id (Spec.map (CommRingCat.ofHom conjugation.toRingHom)))

private abbrev basePoint : Spec (.of ℝ) := default
local instance : Algebra ℝ (fieldCanonicalResidueClosure ℝ basePoint) :=
  fieldCanonicalResidueClosureAlgebra ℝ basePoint

example :
    fieldCanonicalResidueClosureEquiv ℝ ℂ basePoint
      (algebraMap ℝ (fieldCanonicalResidueClosure ℝ basePoint) (3 : ℝ)) = (3 : ℂ) := by
  simpa using fieldCanonicalResidueClosureEquiv_algebraMap ℝ ℂ basePoint (3 : ℝ)

end MathlibExtTest.InvariantSkyscraperConjugation
