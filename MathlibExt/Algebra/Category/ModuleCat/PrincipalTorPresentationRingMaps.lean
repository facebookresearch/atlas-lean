/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationNaturality
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationRingMap

/-!
# Ring-map compatibility of principal presentation morphisms

A ring map sends the algebraic presentation relation to its actual
image relation. The native first-derived quotient maps commute with the
existing change-of-rings comparison of the two regular tensor models.
This follows from the connecting-normalized annihilator readers, which
both retain the original coefficient element and its degree-one action.

Only the two original and two image presentation scalars are required
to be left-regular. No flatness of the ring map or coefficient module is
assumed. Both rings and the coefficient carrier have independent levels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS v

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
  (f : R →+* S) (N : ModuleCat.{max uR uS v} S)

theorem principalPresentationRelation_map {a b r s : R} (h : s * a = b * r) :
    f s * f a = f b * f r :=
  principalPresentation_ring_condition f a b r s h

/-- Restriction reads the same degree-one scalar before and after the ring map. -/
@[reassoc]
theorem annihilatorPresentationMap_ring (a b r s : R) (h : s * a = b * r) :
    annihilatorPresentationMap R (ringMapRestrictedCoefficient f N) a b r s h ≫
        (principalAnnihilatorRingIso f N b).hom =
      (principalAnnihilatorRingIso f N a).hom ≫
        annihilatorPresentationMap S N (f a) (f b) (f r) (f s)
          (principalPresentationRelation_map f h) := by
  simpa only [annihilatorPresentationMap] using
    principalAnnihilatorPresentationMap_ringMap f N a b r s h

/-- The original native first-derived quotient maps commute with the free-model comparison. -/
@[reassoc]
theorem principalRightTorPresentationMap_ring (a b r s : R)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b)) (h : s * a = b * r) :
    ((sourceRingTensor f N).leftDerived 1).map
        (principalQuotientMap.{uR, max uR uS v} R a b r s h) ≫
          principalRightTorChangeOfRings f N b hb hfb =
      principalRightTorChangeOfRings f N a ha hfa ≫
        ((targetRingTensor.{uR, uS, v} (S := S) N).leftDerived 1).map
          (principalQuotientMap.{uS, max uR uS v} S (f a) (f b) (f r) (f s)
            (principalPresentationRelation_map f h)) := by
  simpa only [principalRightTorPresentationMap] using
    principalRightTorPresentationMap_ringMap f N a b r s h ha hb hfa hfb

/-- The same square on an original coefficient retains the actual class of `r • n`. -/
theorem principalRightTorPresentationClass_ring (a b r s : R)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b)) (h : s * a = b * r)
    (n : N) (hn : f a • n = 0) :
    principalRightTorChangeOfRings f N b hb hfb
      (((sourceRingTensor f N).leftDerived 1).map
        (principalQuotientMap.{uR, max uR uS v} R a b r s h)
          (principalRightTorOneClass.{uR, max uR uS v} R
            (ringMapRestrictedCoefficient f N) a ha n hn)) =
      principalRightTorOneClass.{uS, max uR uS v} S N (f b) hfb (f r • n)
        (by rw [← mul_smul, ← principalPresentationRelation_map f h,
          mul_smul, hn, smul_zero]) := by
  apply (AddCommGrpCat.mono_iff_injective
    (principalRightTorOneIso.{uS, max uR uS v} S N (f b) hfb).hom).1
    (by infer_instance)
  rw [principalRightTorOneClass_read]
  have hc := ConcreteCategory.congr_hom
    (principalRightTorChangeOfRings_annihilator f N b hb hfb)
      (((sourceRingTensor f N).leftDerived 1).map
        (principalQuotientMap.{uR, max uR uS v} R a b r s h)
          (principalRightTorOneClass.{uR, max uR uS v} R
            (ringMapRestrictedCoefficient f N) a ha n hn))
  have hp := ConcreteCategory.congr_hom
    (principalRightTorOneIso_presentation.{uR, max uR uS v} R
      (ringMapRestrictedCoefficient f N) a b r s ha hb h)
        (principalRightTorOneClass.{uR, max uR uS v} R
          (ringMapRestrictedCoefficient f N) a ha n hn)
  simp only [AddCommGrpCat.comp_apply, principalRightTorOneClass_read,
    annihilatorPresentationMap] at hp
  simpa only [AddCommGrpCat.comp_apply, hp, principalRightTorOneClass_read,
    annihilatorPresentationMap, principalAnnihilatorRingIso] using hc

/-- A coefficient map intertwines the presentation map and the ring comparison together. -/
@[reassoc]
theorem principalRightTorPresentationMap_ring_coefficient (a b r s : R)
    (hb : IsLeftRegular b) (hfb : IsLeftRegular (f b)) (h : s * a = b * r)
    {N' : ModuleCat.{max uR uS v} S} (g : N ⟶ N') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map
        ((ModuleCat.restrictScalars f).map g)) 1).app
      (quotient.{uR, max uR uS v} R a) ≫
        ((sourceRingTensor f N').leftDerived 1).map
          (principalQuotientMap.{uR, max uR uS v} R a b r s h) ≫
            principalRightTorChangeOfRings f N' b hb hfb =
      ((sourceRingTensor f N).leftDerived 1).map
          (principalQuotientMap.{uR, max uR uS v} R a b r s h) ≫
        principalRightTorChangeOfRings f N b hb hfb ≫
          (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor S).flip.map g) 1).app
            (quotient.{uS, max uR uS v} S (f b)) := by
  rw [principalRightTorPresentationMap_coefficient_assoc]
  rw [principalRightTorChangeOfRings_coefficient]

end ModuleCat.RegularElement
