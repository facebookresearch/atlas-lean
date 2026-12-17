/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtPresentation
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalRingMap
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Actual principal Ext restriction along a ring map

The native regular ring map induces a map from the original right
quotient to the restricted scalar-image quotient. Native exact restriction
of scalars then maps Ext, and the quotient map pulls that class back.
For a scalar and its image that are left regular, this actual comparison
sends the original positive class of `m` to the class of the same `m`.

Its additive cokernel reader is the identity on coefficients. The resulting
map is an isomorphism for these two principal presentations, without a
flatness hypothesis or preservation of projectives by restriction.
Coefficient and presentation maps preserve the original connecting class.
The two rings and the original coefficient universe are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe uR uS v w t

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

abbrev restrictedRightCoefficient (M : ModuleCat.{max uR uS v} Sᵐᵒᵖ) :
    ModuleCat.{max uR uS v} Rᵐᵒᵖ := (ModuleCat.restrictScalars f.op).obj M

/-- The native regular carrier map commutes with the actual principal differential. -/
@[reassoc]
theorem regularRingHom_presentation_differential (a : R) :
    leftMultiplication.{uR, max uR uS v} R a ≫ regularRingHom f =
      regularRingHom f ≫ (ModuleCat.restrictScalars f.op).map
        (leftMultiplication.{uS, max uR uS v} S (f a)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f (a * x.down.unop) = f a * f x.down.unop
  exact f.map_mul _ _

/-- The actual principal quotient maps to the native restricted scalar-image quotient. -/
def quotientRightRingMap (a : R) :
    quotient.{uR, max uR uS v} R a ⟶
      (ModuleCat.restrictScalars f.op).obj (quotient.{uS, max uR uS v} S (f a)) :=
  cokernel.desc (leftMultiplication.{uR, max uR uS v} R a)
    (regularRingHom f ≫ (ModuleCat.restrictScalars f.op).map
      (cokernel.π (leftMultiplication.{uS, max uR uS v} S (f a)))) (by
    rw [← Category.assoc, regularRingHom_presentation_differential, Category.assoc,
      ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero])

/-- The ring-map quotient retains the original regular representative. -/
@[reassoc (attr := simp)]
theorem quotientRightRingMap_π (a : R) :
    cokernel.π (leftMultiplication.{uR, max uR uS v} R a) ≫ quotientRightRingMap f a =
      regularRingHom f ≫ (ModuleCat.restrictScalars f.op).map
        (cokernel.π (leftMultiplication.{uS, max uR uS v} S (f a))) :=
  cokernel.π_desc _ _ _

/-- The actual morphism from the original presentation to its restricted ring-image presentation. -/
def rightSequenceRingMap (a : R) :
    sequence.{uR, max uR uS v} R a ⟶
      (sequence.{uS, max uR uS v} S (f a)).map (ModuleCat.restrictScalars f.op) where
  τ₁ := regularRingHom f
  τ₂ := regularRingHom f
  τ₃ := quotientRightRingMap f a
  comm₁₂ := (regularRingHom_presentation_differential f a).symm
  comm₂₃ := (quotientRightRingMap_π f a).symm

variable (M : ModuleCat.{max uR uS v} Sᵐᵒᵖ)

/-- Evaluation at the native regular unit commutes with restriction and the original ring map. -/
theorem regularHomFrom_ringMap (m : M) :
    regularRingHom f ≫ (ModuleCat.restrictScalars f.op).map
        (regularHomFrom.{uS, max uR uS v} S M m) =
      regularHomFrom.{uR, max uR uS v} R (restrictedRightCoefficient f M) m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.op x.down • m = x.down • (m : restrictedRightCoefficient f M)
  rfl

/-- Native restriction reads the same original coefficient right action. -/
theorem coefficientRightAction_restrictScalars (a : R) :
    coefficientRightAction R a (restrictedRightCoefficient f M) =
      coefficientRightAction S (f a) M := by
  apply AddMonoidHom.ext
  intro m
  rfl

/-- The additive scalar cokernels coincide under the native restricted coefficient action. -/
def coefficientRightCokernelRestrictionIso (a : R) :
    coefficientRightCokernel S (f a) M ≅
      coefficientRightCokernel R a (restrictedRightCoefficient f M) := Iso.refl _

/-- The ring comparison keeps the same original additive cokernel representative. -/
@[reassoc (attr := simp)]
theorem coefficientRightCokernelRestrictionIso_π (a : R) :
    cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction S (f a) M)) ≫
        (coefficientRightCokernelRestrictionIso f M a).hom =
      cokernel.π (AddCommGrpCat.ofHom
        (coefficientRightAction R a (restrictedRightCoefficient f M))) := by
  simp only [coefficientRightCokernelRestrictionIso, Iso.refl_hom, comp_id]

/-- Exact restriction followed by actual quotient pullback defines the native Ext comparison. -/
def quotientExtOneChangeOfRings (a : R) :
    AddCommGrpCat.of (Ext.{max uR uS v} (quotient.{uS, max uR uS v} S (f a)) M 1) ⟶
      AddCommGrpCat.of (Ext.{max uR uS v} (quotient.{uR, max uR uS v} R a)
        (restrictedRightCoefficient f M) 1) :=
  AddCommGrpCat.ofHom
    (((Ext.mk₀ (quotientRightRingMap f a)).precomp (restrictedRightCoefficient f M)
      (zero_add 1)).comp ((ModuleCat.restrictScalars f.op).mapExtAddHom
        (quotient.{uS, max uR uS v} S (f a)) M 1))

/-- The original positive connecting class commutes with the actual regular ring map. -/
theorem rightSequenceRingMap_extClass (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    (sequence_shortExact.{uR, max uR uS v} R a ha).extClass.comp
        (Ext.mk₀ (regularRingHom f)) (add_zero 1) =
      (Ext.mk₀ (quotientRightRingMap f a)).comp
        ((sequence_shortExact.{uS, max uR uS v} S (f a) hfa).map_of_exact
          (ModuleCat.restrictScalars f.op)).extClass (zero_add 1) :=
  (sequence_shortExact.{uR, max uR uS v} R a ha).extClass_naturality
    ((sequence_shortExact.{uS, max uR uS v} S (f a) hfa).map_of_exact
      (ModuleCat.restrictScalars f.op)) (rightSequenceRingMap f a)

/-- The actual restriction comparison sends the positive class of `m` to that same coefficient. -/
theorem quotientExtOneChangeOfRings_class (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (m : M) :
    quotientExtOneChangeOfRings f M a
        (quotientExtOneClass.{uS, max uR uS v} S M (f a) hfa m) =
      quotientExtOneClass.{uR, max uR uS v} R (restrictedRightCoefficient f M) a ha m := by
  let U := ModuleCat.restrictScalars f.op
  let hS := sequence_shortExact.{uS, max uR uS v} S (f a) hfa
  let hR := sequence_shortExact.{uR, max uR uS v} R a ha
  change (Ext.mk₀ (quotientRightRingMap f a)).comp
      ((hS.extClass.comp (Ext.mk₀ (regularHomFrom.{uS, max uR uS v} S M m))
        (add_zero 1)).mapExactFunctor U) (zero_add 1) = _
  rw [ShortComplex.ShortExact.extClass_comp_mk₀_mapExactFunctor]
  have h := ShortComplex.ShortExact.extClass_comp_mk₀_naturality (hS.map_of_exact U)
    hR (rightSequenceRingMap f a) (U.map (regularHomFrom.{uS, max uR uS v} S M m))
  simpa only [rightSequenceRingMap, regularHomFrom_ringMap] using h

/-- The actual principal Ext map is normalized by the unchanged additive coefficient cokernel. -/
@[reassoc]
theorem quotientExtOneChangeOfRings_cokernel (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    quotientExtOneChangeOfRings f M a ≫
        (quotientExtOneIso.{uR, max uR uS v} R (restrictedRightCoefficient f M) a ha).hom =
      (quotientExtOneIso.{uS, max uR uS v} S M (f a) hfa).hom ≫
        (coefficientRightCokernelRestrictionIso f M a).hom := by
  apply (cancel_epi (quotientExtOneIso.{uS, max uR uS v} S M (f a) hfa).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction S (f a) M)))).1
  apply AddCommGrpCat.ext
  intro m
  change (quotientExtOneIso.{uR, max uR uS v} R (restrictedRightCoefficient f M) a ha).hom
      (quotientExtOneChangeOfRings f M a
        ((quotientExtOneIso.{uS, max uR uS v} S M (f a) hfa).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction S (f a) M)) m))) =
    (coefficientRightCokernelRestrictionIso f M a).hom
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction S (f a) M)) m)
  rw [quotientExtOneIso_inv_mk,
    quotientExtOneChangeOfRings_class f M a ha hfa, quotientExtOneIso_class]
  exact (ConcreteCategory.congr_hom (coefficientRightCokernelRestrictionIso_π f M a) m).symm

/-- The actual ring comparison is an isomorphism for the two regular principal presentations. -/
theorem quotientExtOneChangeOfRings_isIso (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) : IsIso (quotientExtOneChangeOfRings f M a) := by
  have h : quotientExtOneChangeOfRings f M a =
      (quotientExtOneIso.{uS, max uR uS v} S M (f a) hfa).hom ≫
        (coefficientRightCokernelRestrictionIso f M a).hom ≫
          (quotientExtOneIso.{uR, max uR uS v} R (restrictedRightCoefficient f M) a ha).inv := by
    apply (cancel_mono
      (quotientExtOneIso.{uR, max uR uS v} R (restrictedRightCoefficient f M) a ha).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, comp_id, quotientExtOneChangeOfRings_cokernel]
  rw [h]
  infer_instance

/-- Arbitrary linear coefficients commute with the actual scalar restriction comparison. -/
@[reassoc]
theorem quotientExtOneChangeOfRings_coefficient (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) {M' : ModuleCat.{max uR uS v} Sᵐᵒᵖ} (g : M ⟶ M') :
    quotientExtOneCoefficientMap S M (f a) g ≫ quotientExtOneChangeOfRings f M' a =
      quotientExtOneChangeOfRings f M a ≫
        quotientExtOneCoefficientMap R (restrictedRightCoefficient f M) a
          ((ModuleCat.restrictScalars f.op).map g) := by
  apply (cancel_mono
    (quotientExtOneIso.{uR, max uR uS v} R (restrictedRightCoefficient f M') a ha).hom).1
  simp only [Category.assoc, quotientExtOneChangeOfRings_cokernel,
    quotientExtOneChangeOfRings_cokernel_assoc, quotientExtOneIso_coefficient,
    quotientExtOneIso_coefficient_assoc, coefficientRightCokernelRestrictionIso,
    Iso.refl_hom, comp_id, id_comp]
  rfl

/-- A ring map preserves the actual right-module presentation relation. -/
theorem rightPresentation_ring_condition (a b r s : R) (h : b * r = s * a) :
    f b * f r = f s * f a := by rw [← f.map_mul, h, f.map_mul]

/-- Presentation pullback and ring restriction have the same native coefficient reader. -/
@[reassoc]
theorem quotientExtOneChangeOfRings_presentation (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b)) :
    quotientExtOnePullback.{uS, max uR uS v} S M (f a) (f b) (f r) (f s)
        (rightPresentation_ring_condition f a b r s h) ≫ quotientExtOneChangeOfRings f M a =
      quotientExtOneChangeOfRings f M b ≫
        quotientExtOnePullback.{uR, max uR uS v} R (restrictedRightCoefficient f M) a b r s h := by
  apply (cancel_mono
    (quotientExtOneIso.{uR, max uR uS v} R (restrictedRightCoefficient f M) a ha).hom).1
  simp only [Category.assoc, quotientExtOneChangeOfRings_cokernel,
    quotientExtOneChangeOfRings_cokernel_assoc, quotientExtOnePullback_cokernel,
    quotientExtOnePullback_cokernel_assoc, coefficientRightCokernelRestrictionIso,
    Iso.refl_hom, comp_id, id_comp]
  rfl

/-- A coefficient of independent original height uses the native common module lift. -/
abbrev quotientExtOneChangeOfRingsAt (a : R) (N : ModuleCat.{w} Sᵐᵒᵖ) :
    let L := ModuleCat.uliftFunctor.{max uR uS w t, w} Sᵐᵒᵖ
    AddCommGrpCat.of (Ext.{max uR uS w t} (quotient.{uS, max uR uS w t} S (f a)) (L.obj N) 1) ⟶
      AddCommGrpCat.of (Ext.{max uR uS w t} (quotient.{uR, max uR uS w t} R a)
        ((ModuleCat.restrictScalars f.op).obj (L.obj N)) 1) :=
  quotientExtOneChangeOfRings.{uR, uS, max w t} f
    ((ModuleCat.uliftFunctor.{max uR uS w t, w} Sᵐᵒᵖ).obj N) a

end ModuleCat.RegularElement
