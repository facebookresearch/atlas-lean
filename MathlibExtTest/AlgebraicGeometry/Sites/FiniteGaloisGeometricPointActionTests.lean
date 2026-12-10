/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.Sites.FieldGeometricStalkGaloisAction
import MathlibExt.AlgebraicGeometry.Sites.FieldFiniteEtaleBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.FinitePresentation
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Algebra.Group.ULift
meta import Mathlib.Tactic.NormNum

/-!
# A nonconstant Galois action on a finite étale geometric point

For ℂ/ℝ, conjugation sends the identity geometric lift of Spec(ℂ) to the conjugate lift.
The two lifts are distinct, detected by their values i and -i. Both lifts have actual finite
Galois refinements. The same common-universe point construction is used by the continuous
Galois action on the stalk of the integral sheaf with coefficient height one.

For the skyscraper sheaf at this geometric point, a section takes the values one and two
on the identity and conjugate lifts. The stalk/skyscraper adjunction reads those values
from their germs. Conjugation exchanges the two nonzero germs, and the finite Galois
section-colimit comparison carries the same action and readback.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections
noncomputable section
set_option autoImplicit false

namespace FiniteGaloisGeometricPointActionTests

private instance : IsSepClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
private instance : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation :=
    (Algebra.FinitePresentation.of_finiteType (R := ℝ) (A := ℂ)).mp inferInstance
private abbrev conjugation : Gal(ℂ/ℝ) := Complex.conjAe
private abbrev finiteComplex := CommAlgCat.FiniteEtale.of ℝ ℂ
private abbrev U := (fieldFiniteEtaleToEtale ℝ).obj (op finiteComplex)
private abbrev e := fieldFiniteEtaleFiberEquiv ℝ ℂ (op finiteComplex)
private abbrev identityPoint := e.symm (AlgHom.id ℝ ℂ)
private abbrev conjugatePoint := e.symm Complex.conjAe.toAlgHom
private abbrev commonMapped :=
  (fieldGaloisCommonFiberMap.{0, 1} ℝ ℂ conjugation).app U (ULift.up identityPoint)

private lemma mapped_eq_conjugate : commonMapped = ULift.up conjugatePoint := by
  apply ULift.ext
  apply Over.OverMorphism.ext
  refine (fieldGaloisCommonFiberMap_left.{0, 1} ℝ ℂ conjugation U identityPoint).trans ?_
  change Spec.map (CommRingCat.ofHom conjugation.toRingHom) ≫
      Spec.map (𝟙 (CommRingCat.of ℂ)) =
    Spec.map (CommRingCat.ofHom conjugation.toRingHom)
  rw [Spec.map_id, Category.comp_id]

private lemma points_distinct : identityPoint ≠ conjugatePoint := by
  intro h
  have hm := e.symm.injective h
  have hv := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f Complex.I) hm
  have hi := congrArg Complex.im hv
  norm_num at hi

example : e identityPoint Complex.I = Complex.I := by
  rw [Equiv.apply_symm_apply]
  rfl

example : e conjugatePoint Complex.I = -Complex.I := by
  rw [Equiv.apply_symm_apply]
  exact Complex.conj_I

example : commonMapped = ULift.up conjugatePoint := mapped_eq_conjugate

example : commonMapped ≠ ULift.up identityPoint := by
  rw [mapped_eq_conjugate]
  intro h
  exact points_distinct (congrArg ULift.down h).symm

example : ∃ (L : FiniteGaloisIntermediateField ℝ ℂ)
    (r : fieldFiniteGaloisEtale ℝ ℂ L ⟶ U),
      (fieldGeometricPoint ℝ ℂ).fiber.map r (fieldFiniteGaloisPoint ℝ ℂ L) = identityPoint :=
  fieldFiniteGalois_refines_point ℝ ℂ U identityPoint

example : ∃ (L : FiniteGaloisIntermediateField ℝ ℂ)
    (r : fieldFiniteGaloisEtale ℝ ℂ L ⟶ U),
      (fieldGeometricPoint ℝ ℂ).fiber.map r (fieldFiniteGaloisPoint ℝ ℂ L) = conjugatePoint :=
  fieldFiniteGalois_refines_point ℝ ℂ U conjugatePoint

private abbrev Q := integralSheaf.{0, 1} (Spec (.of ℝ))

example : Continuous
    (fun p : Gal(ℂ/ℝ) × fieldGeometricStalkCarrier.{0, 1} ℝ ℂ Q => p.1 • p.2) :=
  fieldGeometricStalk_continuous_action.{0, 1} ℝ ℂ Q

example : (fieldGeometricStalkGaloisFunctor.{0, 1} ℝ ℂ).obj Q =
    fieldGeometricStalkGaloisObject.{0, 1} ℝ ℂ Q := rfl

private abbrev Φ := smallEtaleGeometricPointCommon.{0, 1} (Spec.algebraMap ℝ ℂ)
private abbrev Z := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev skyQ := (Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{1})).obj Z
private abbrev S := smallEtaleCommonGeometricStalk.{0, 1} (Spec.algebraMap ℝ ℂ)
private abbrev values : Φ.fiber.obj U → AddCommGrpCat.{1} := fun _ => Z

private def coefficientAt (z : Φ.fiber.obj U) : Z ⟶ Z := by
  classical
  exact if z = ULift.up identityPoint then 𝟙 Z else (2 : ℤ) • 𝟙 Z

private lemma coefficientAt_identity : coefficientAt (ULift.up identityPoint) = 𝟙 Z := by
  classical
  unfold coefficientAt
  exact if_pos rfl

private lemma coefficientAt_conjugate :
    coefficientAt (ULift.up conjugatePoint) = (2 : ℤ) • 𝟙 Z := by
  classical
  have hz : (ULift.up conjugatePoint : Φ.fiber.obj U) ≠ ULift.up identityPoint := by
    intro h
    exact points_distinct (congrArg ULift.down h).symm
  unfold coefficientAt
  exact if_neg hz

private abbrev sectionMap : Z ⟶ skyQ.obj.obj (op U) := Pi.lift coefficientAt
private def distinctSection : skyQ.obj.obj (op U) := sectionMap (ULift.up (1 : ℤ))
private def germ (z : (fieldGeometricPoint ℝ ℂ).fiber.obj U) :
    fieldGeometricStalkCarrier.{0, 1} ℝ ℂ skyQ :=
  Φ.toPresheafFiber U (ULift.up z) skyQ.obj distinctSection

private abbrev reader : S.obj skyQ ⟶ Z :=
  Φ.skyscraperPresheafHomEquiv.symm (𝟙 skyQ.obj)
private def read (x : fieldGeometricStalkCarrier.{0, 1} ℝ ℂ skyQ) : ℤ := (reader x).down

private lemma reader_germ (z : (fieldGeometricPoint ℝ ℂ).fiber.obj U) :
    reader (germ z) = coefficientAt (ULift.up z) (ULift.up (1 : ℤ)) := by
  have h := Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm
    (𝟙 skyQ.obj) U (ULift.up z)
  have he := ConcreteCategory.congr_hom h distinctSection
  change reader (germ z) = (Pi.π values (ULift.up z)) distinctSection at he
  have hp := ConcreteCategory.congr_hom
    (Pi.lift_comp_π (f := values) coefficientAt (ULift.up z)) (ULift.up (1 : ℤ))
  change (Pi.π values (ULift.up z)) distinctSection =
    coefficientAt (ULift.up z) (ULift.up (1 : ℤ)) at hp
  exact he.trans hp

private lemma read_identity_germ : read (germ identityPoint) = 1 := by
  have hc := congrArg (fun f : Z ⟶ Z => f (ULift.up (1 : ℤ))) coefficientAt_identity
  exact congrArg (fun x : Z => x.down) ((reader_germ identityPoint).trans hc)

private lemma read_conjugate_germ : read (germ conjugatePoint) = 2 := by
  have hc := congrArg (fun f : Z ⟶ Z => f (ULift.up (1 : ℤ))) coefficientAt_conjugate
  calc
    read (germ conjugatePoint) = (((2 : ℤ) • 𝟙 Z) (ULift.up (1 : ℤ))).down :=
      congrArg (fun x : Z => x.down) ((reader_germ conjugatePoint).trans hc)
    _ = 2 := by
      change (2 : ℤ) • (1 : ℤ) = 2
      norm_num

private lemma identity_germ_nonzero : germ identityPoint ≠ 0 := by
  intro h
  have hv := congrArg reader h
  rw [reader.hom.map_zero] at hv
  have hd := congrArg ULift.down hv
  change read (germ identityPoint) = 0 at hd
  rw [read_identity_germ] at hd
  norm_num at hd

private lemma germs_distinct : germ identityPoint ≠ germ conjugatePoint := by
  intro h
  have hd := congrArg read h
  rw [read_identity_germ, read_conjugate_germ] at hd
  norm_num at hd

private lemma conjugation_identity_germ :
    conjugation • germ identityPoint = germ conjugatePoint := by
  have hz : fieldGaloisOver ℝ ℂ conjugation ≫ identityPoint = conjugatePoint :=
    congrArg ULift.down mapped_eq_conjugate
  have h := fieldGeometricStalk_smul_germ.{0, 1} ℝ ℂ skyQ conjugation U
    identityPoint distinctSection
  change conjugation • germ identityPoint =
    germ (fieldGaloisOver ℝ ℂ conjugation ≫ identityPoint) at h
  rw [hz] at h
  exact h

private lemma conjugation_conjugate_germ :
    conjugation • germ conjugatePoint = germ identityPoint := by
  have hc : conjugation * conjugation = 1 := by
    apply AlgEquiv.ext
    intro z
    change star (star z) = z
    exact star_star z
  rw [← conjugation_identity_germ, ← mul_smul, hc, one_smul]

private abbrev L : FiniteGaloisIntermediateField ℝ ℂ :=
  (fieldFiniteGalois_refines_point ℝ ℂ U identityPoint).choose
private abbrev refinement : fieldFiniteGaloisEtale ℝ ℂ L ⟶ U :=
  (fieldFiniteGalois_refines_point ℝ ℂ U identityPoint).choose_spec.choose
private lemma refinement_point :
    (fieldGeometricPoint ℝ ℂ).fiber.map refinement (fieldFiniteGaloisPoint ℝ ℂ L) =
      identityPoint :=
  (fieldFiniteGalois_refines_point ℝ ℂ U identityPoint).choose_spec.choose_spec

private def refinedSection : skyQ.obj.obj (op (fieldFiniteGaloisEtale ℝ ℂ L)) :=
  skyQ.obj.map refinement.op distinctSection
private abbrev D := fieldFiniteGaloisSectionDiagram.{0, 1} ℝ ℂ skyQ
private abbrev E := fieldFiniteGaloisStalkAddEquiv.{0, 1} ℝ ℂ skyQ
private def finiteClass : (colimit D : AddCommGrpCat.{1}) := colimit.ι D L refinedSection
private def transportedClass : (colimit D : AddCommGrpCat.{1}) :=
  colimit.ι D L (skyQ.obj.map (fieldFiniteGaloisRestriction ℝ ℂ conjugation L).op
    refinedSection)

private lemma finiteClass_germ : E finiteClass = germ identityPoint := by
  change E (colimit.ι D L refinedSection) = _
  rw [fieldFiniteGaloisStalkAddEquiv_ι]
  have h := Φ.toPresheafFiber_w_apply refinement
    (ULift.up (fieldFiniteGaloisPoint ℝ ℂ L)) skyQ.obj distinctSection
  have hp : Φ.fiber.map refinement (ULift.up (fieldFiniteGaloisPoint ℝ ℂ L)) =
      ULift.up identityPoint := congrArg ULift.up refinement_point
  rw [hp] at h
  exact h

private lemma finiteClass_action : conjugation • E finiteClass = E transportedClass :=
  fieldGeometricStalk_smul_finite_colimit.{0, 1} ℝ ℂ skyQ conjugation L refinedSection

private lemma transportedClass_germ : E transportedClass = germ conjugatePoint := by
  rw [← finiteClass_action, finiteClass_germ, conjugation_identity_germ]

example : read (germ identityPoint) = 1 := read_identity_germ
example : read (germ conjugatePoint) = 2 := read_conjugate_germ
example : germ identityPoint ≠ 0 ∧ germ conjugatePoint ≠ 0 := by
  refine ⟨identity_germ_nonzero, ?_⟩
  intro h
  have hi := conjugation_conjugate_germ
  rw [h, smul_zero] at hi
  exact identity_germ_nonzero hi.symm
example : conjugation • germ identityPoint = germ conjugatePoint := conjugation_identity_germ
example : conjugation • germ conjugatePoint = germ identityPoint := conjugation_conjugate_germ

example : conjugation • germ identityPoint ≠ germ identityPoint := by
  rw [conjugation_identity_germ]
  exact Ne.symm germs_distinct

example : ((fieldGeometricStalkGaloisObject.{0, 1} ℝ ℂ skyQ).obj.obj.ρ conjugation).asHom.hom
    (germ identityPoint) = germ conjugatePoint := by
  rw [fieldGeometricStalkGaloisObject_action]
  exact conjugation_identity_germ

example : E finiteClass = germ identityPoint := finiteClass_germ
example : E.symm (germ identityPoint) = finiteClass := by
  rw [← finiteClass_germ, E.symm_apply_apply]

example : finiteClass ≠ 0 := by
  intro h
  have hg := finiteClass_germ
  rw [h, map_zero] at hg
  exact identity_germ_nonzero hg.symm

example : conjugation • E finiteClass = E transportedClass := finiteClass_action
example : read (E transportedClass) = 2 := by
  rw [transportedClass_germ, read_conjugate_germ]

example : E transportedClass ≠ E finiteClass := by
  rw [transportedClass_germ, finiteClass_germ]
  exact Ne.symm germs_distinct

end FiniteGaloisGeometricPointActionTests
