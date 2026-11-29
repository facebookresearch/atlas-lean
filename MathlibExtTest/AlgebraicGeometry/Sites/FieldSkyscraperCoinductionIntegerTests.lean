/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.FieldInjectiveContinuousCochainAcyclicity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.FinitePresentation
public meta import Mathlib.Tactic.NormNum

/-!
# A nonconstant integer skyscraper germ under the coinduction comparison

The real/complex finite étale object has distinct identity and conjugation points. A section
of the geometric skyscraper with lifted integer coefficients takes the values `3` and `0`
at these points. Its actual stalk germ therefore maps to a nonconstant continuous coinduced
function: the values at `1` and inverse conjugation are respectively `3` and `0`.

The field and Galois group remain in universe zero while the coefficient and common-point
fibers are raised to one. The germ is constructed through native product coordinates before
the comparison is applied; it is not selected using the comparison inverse.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.FieldSkyscraperCoinductionInteger

private instance : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex
private instance : IsGalois ℝ ℂ := inferInstance
private instance : IsSepClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
private instance : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation :=
    (Algebra.FinitePresentation.of_finiteType (R := ℝ) (A := ℂ)).mp inferInstance

private abbrev A := CommAlgCat.FiniteEtale.of ℝ ℂ
private abbrev U := (fieldFiniteEtaleToEtale ℝ).obj (op A)
private abbrev conjugation : Gal(ℂ/ℝ) := Complex.conjAe
private abbrev idPoint :=
  (fieldFiniteEtaleFiberEquiv ℝ ℂ (op A)).symm (AlgHom.id ℝ ℂ)
private abbrev conjPoint := fieldGaloisOver ℝ ℂ conjugation ≫ idPoint
private abbrev Φ := smallEtaleGeometricPointCommon.{0, 1} (Spec.algebraMap ℝ ℂ)
private abbrev p0 : Φ.fiber.obj U := ULift.up idPoint
private abbrev p1 : Φ.fiber.obj U := ULift.up conjPoint
private abbrev Z := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev Q := Φ.skyscraperSheafFunctor.obj Z
private abbrev T := fieldGeometricStalkGaloisFunctor.{0, 1} ℝ ℂ
private abbrev values : Φ.fiber.obj U → AddCommGrpCat.{1} := fun _ => Z

private lemma points_ne : p1 ≠ p0 := by
  intro h
  have hg : (fieldFiniteEtaleFiberEquiv ℝ ℂ (op A)) conjPoint =
      conjugation • (fieldFiniteEtaleFiberEquiv ℝ ℂ (op A)) idPoint :=
    (fieldFiniteEtaleFiberEquivariant ℝ ℂ (op A)).map_smul conjugation idPoint
  have hid := (fieldFiniteEtaleFiberEquiv ℝ ℂ (op A)).apply_symm_apply (AlgHom.id ℝ ℂ)
  have hpoint : conjPoint = idPoint := congrArg ULift.down h
  have he := congrArg (fieldFiniteEtaleFiberEquiv ℝ ℂ (op A)) hpoint
  have hc : conjugation • (AlgHom.id ℝ ℂ) = AlgHom.id ℝ ℂ :=
    (congrArg (fun f => conjugation • f) hid).symm.trans (hg.symm.trans (he.trans hid))
  have hi := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => (f Complex.I).im) hc
  change ((starRingEnd ℂ) Complex.I).im = Complex.I.im at hi
  rw [Complex.conj_I] at hi
  norm_num at hi

private def coordinates (p : Φ.fiber.obj U) : Z ⟶ values p := by
  classical
  exact if p = p0 then (3 : ℕ) • (𝟙 Z) else 0
private def column : Z ⟶ Q.obj.obj (op U) := Pi.lift coordinates
private def section : Q.obj.obj (op U) := column (ULift.up (1 : ℤ))
private abbrev projection (p : Φ.fiber.obj U) : Q.obj.obj (op U) ⟶ Z := Pi.π values p

private lemma section_p0 : projection p0 section = ULift.up (3 : ℤ) := by
  classical
  have h : column ≫ projection p0 = (3 : ℕ) • (𝟙 Z) :=
    (Limits.Pi.lift_comp_π (f := values) coordinates p0).trans (if_pos rfl)
  have hv := ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
  simpa only [ConcreteCategory.comp_apply] using hv

private lemma section_p1 : projection p1 section = 0 := by
  classical
  have h : column ≫ projection p1 = 0 :=
    (Limits.Pi.lift_comp_π (f := values) coordinates p1).trans (if_neg points_ne)
  have hv := ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
  simpa only [ConcreteCategory.comp_apply] using hv

private def germ : DiscreteAbelianAction.underlying (T.obj Q) :=
  Φ.toPresheafFiber U p0 Q.obj section
private def conjugateGerm : DiscreteAbelianAction.underlying (T.obj Q) :=
  Φ.toPresheafFiber U p1 Q.obj section
private abbrev comparison := fieldGaloisSkyscraperCoindIso.{0, 1} ℝ ℂ
private abbrev function := DiscreteAbelianAction.coindFunction.{0, 1}
  (DiscreteAbelianAction.trivialObject Gal(ℂ/ℝ) Z)
private abbrev ε := Φ.skyscraperSheafAdjunction.counit.app Z

private lemma germ_value : ε germ = ULift.up (3 : ℤ) := by
  have h := ConcreteCategory.congr_hom
    (GrothendieckTopology.Point.toPresheafFiber_skyscraperSheafAdjunction_counit Φ Z U p0)
    section
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans section_p0

private lemma conjugate_value : ε conjugateGerm = 0 := by
  have h := ConcreteCategory.congr_hom
    (GrothendieckTopology.Point.toPresheafFiber_skyscraperSheafAdjunction_counit Φ Z U p1)
    section
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans section_p1

private lemma action_germ : conjugation • germ = conjugateGerm :=
  fieldGeometricStalk_smul_germ.{0, 1} ℝ ℂ Q conjugation U idPoint section

private lemma value_one :
    function (DiscreteAbelianAction.homToAdd (comparison.hom.app Z) germ) 1 =
      ULift.up (3 : ℤ) :=
  (fieldGaloisSkyscraperCoindIso_counit_apply.{0, 1} ℝ ℂ Z germ).trans germ_value

private lemma value_conjugation_inverse :
    function (DiscreteAbelianAction.homToAdd (comparison.hom.app Z) germ)
      conjugation⁻¹ = 0 := by
  have h := fieldGaloisSkyscraperCoindIso_apply.{0, 1} ℝ ℂ Z germ conjugation⁻¹
  rw [inv_inv, action_germ] at h
  exact h.trans conjugate_value

example : p1 ≠ p0 := points_ne
example : projection p0 section = ULift.up (3 : ℤ) := section_p0
example : projection p1 section = 0 := section_p1
example : ε germ = ULift.up (3 : ℤ) := germ_value
example : ε conjugateGerm = 0 := conjugate_value
example : function (DiscreteAbelianAction.homToAdd (comparison.hom.app Z) germ) 1 =
    ULift.up (3 : ℤ) := value_one
example : function (DiscreteAbelianAction.homToAdd (comparison.hom.app Z) germ)
    conjugation⁻¹ = 0 := value_conjugation_inverse

example : germ ≠ 0 := by
  intro h
  have hv := germ_value
  rw [h, map_zero] at hv
  have hi := congrArg ULift.down hv
  norm_num at hi

example : function (DiscreteAbelianAction.homToAdd (comparison.hom.app Z) germ) 1 ≠
    function (DiscreteAbelianAction.homToAdd (comparison.hom.app Z) germ) conjugation⁻¹ := by
  rw [value_one, value_conjugation_inverse]
  intro h
  have hi := congrArg ULift.down h
  norm_num at hi

end MathlibExtTest.FieldSkyscraperCoinductionInteger
