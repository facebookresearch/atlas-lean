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
meta import Mathlib.Tactic.NormNum

/-!
# A nonconstant Galois action on a finite étale geometric point

For ℂ/ℝ, conjugation sends the identity geometric lift of Spec(ℂ) to the conjugate lift.
The two lifts are distinct, detected by their values i and -i. Both lifts have actual finite
Galois refinements. The same common-universe point construction is used by the continuous
Galois action on the stalk of the integral sheaf with coefficient height one.
-/

open CategoryTheory Opposite AlgebraicGeometry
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

end FiniteGaloisGeometricPointActionTests
