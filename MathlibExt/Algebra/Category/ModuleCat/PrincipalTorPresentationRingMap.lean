/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationMap
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorRingMapComposition

/-!
# Ring-map coherence of principal Tor presentation morphisms

A ring map carries a principal presentation square to its scalar image.
The actual cycle maps commute with the existing balanced `mapAlong`
comparison. When the source and image presentation scalars are left
regular, the same square commutes on the existing first derived groups.

The scalar-annihilator square records the native restricted coefficient
action. Both routes send the original coefficient `n` to `f(r) • n`.
The original rings and coefficient universe remain independent, without
a flatness or projectivity-preserving restriction hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta

namespace ModuleCat.RegularElement

universe uR uS v w t

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

/-- A ring map preserves the actual scalar relation of the presentation square. -/
theorem principalPresentation_ring_condition (a b r s : R) (h : s * a = b * r) :
    f s * f a = f b * f r := by
  rw [← f.map_mul, h, f.map_mul]

variable (N : ModuleCat.{max uR uS v} S) (a b r s : R) (h : s * a = b * r)

/-- The two real kernel routes commute because their degree-one maps commute under `mapAlong`. -/
@[reassoc]
theorem principalTensorCyclePresentationMap_ringMap :
    principalTensorCyclePresentationMap.{uR, max uR uS v} R
        (ringMapRestrictedCoefficient f N) a b r s h ≫ principalTensorCycleRingMap f N b =
      principalTensorCycleRingMap f N a ≫
        principalTensorCyclePresentationMap.{uS, max uR uS v} S N
          (f a) (f b) (f r) (f s) (principalPresentation_ring_condition f a b r s h) := by
  apply (cancel_mono (kernel.ι ((targetRingTensor.{uR, uS, v} (S := S) N).map
    (leftMultiplication.{uS, max uR uS v} S (f b))))).1
  simp only [Category.assoc, principalTensorCyclePresentationMap, principalTensorCycleRingMap,
    kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  exact congrArg
    (fun q => kernel.ι ((sourceRingTensor f N).map
      (leftMultiplication.{uR, max uR uS v} R a)) ≫ q)
    (regularTensorRingMap_differential f N r)

/-- Native restriction of scalars makes both annihilator routes act by `f(r)` on coefficients. -/
@[reassoc]
theorem principalAnnihilatorPresentationMap_ringMap :
    principalAnnihilatorPresentationMap R (ringMapRestrictedCoefficient f N) a b r s h ≫
        (principalAnnihilatorRingIso f N b).hom =
      (principalAnnihilatorRingIso f N a).hom ≫
        principalAnnihilatorPresentationMap S N (f a) (f b) (f r) (f s)
          (principalPresentation_ring_condition f a b r s h) := by
  apply AddCommGrpCat.ext
  intro x
  apply Subtype.ext
  rfl

/-- The existing change-of-rings comparison commutes with actual derived presentation maps. -/
@[reassoc]
theorem principalRightTorPresentationMap_ringMap (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b)) :
    principalRightTorPresentationMap.{uR, max uR uS v} R
        (ringMapRestrictedCoefficient f N) a b r s h ≫
      principalRightTorChangeOfRings f N b hb hfb =
    principalRightTorChangeOfRings f N a ha hfa ≫
      principalRightTorPresentationMap.{uS, max uR uS v} S N
        (f a) (f b) (f r) (f s) (principalPresentation_ring_condition f a b r s h) := by
  apply (cancel_mono (principalRightTorOneIso.{uS, max uR uS v} S N (f b) hfb).hom).1
  simp only [Category.assoc, principalRightTorChangeOfRings_annihilator,
    principalRightTorChangeOfRings_annihilator_assoc,
    principalRightTorPresentationMap_annihilator,
    principalRightTorPresentationMap_annihilator_assoc,
    principalAnnihilatorPresentationMap_ringMap,
    principalAnnihilatorPresentationMap_ringMap_assoc]

end ModuleCat.RegularElement

namespace ModuleCat.RegularElement

universe uR uS w t

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)
  (a b r s : R) (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
  (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b))

/-- The original coefficient universe uses the same coherent square after its native common lift. -/
@[reassoc]
theorem principalRightTorPresentationMapAt_ringMap (N : ModuleCat.{w} S) :
    let L := ModuleCat.uliftFunctor.{max uR uS w t, w} S
    principalRightTorPresentationMap.{uR, max uR uS w t} R
        ((ModuleCat.restrictScalars f).obj (L.obj N)) a b r s h ≫
      principalRightTorChangeOfRingsAt.{uR, uS, w, t} f b hb hfb N =
    principalRightTorChangeOfRingsAt.{uR, uS, w, t} f a ha hfa N ≫
      principalRightTorPresentationMap.{uS, max uR uS w t} S (L.obj N)
        (f a) (f b) (f r) (f s) (principalPresentation_ring_condition f a b r s h) :=
  principalRightTorPresentationMap_ringMap.{uR, uS, max w t} f
    ((ModuleCat.uliftFunctor.{max uR uS w t, w} S).obj N) a b r s h ha hb hfa hfb

end ModuleCat.RegularElement
