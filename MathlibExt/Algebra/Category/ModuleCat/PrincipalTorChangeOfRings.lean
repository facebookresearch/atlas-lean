/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalRingMap

/-!
# Principal Tor change of rings through the real two-term tensor model

For `f : R →+* S`, a scalar `a` left-regular in `R` and `f a` left-regular
in `S`, the actual ring map induces a cycle map between the two tensorized
regular presentations. Transport by their native connecting-normalized
kernel isomorphisms defines the principal Tor comparison. Its annihilator
reader is the identity on the original `S`-coefficient element.

The comparison is an isomorphism even when no global flatness condition is
available. Coefficient maps commute with it. The construction uses the
actual degree maps from `mapAlong`, not a supplied final comparison square
or a projectivity-preserving restriction functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta

namespace ModuleCat.RegularElement

universe uR uS v

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)
  (N : ModuleCat.{max uR uS v} S) (a : R)
  (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a))

abbrev sourceRingTensor := rightTensorGroup.{uR, max uR uS v} R
  (ringMapRestrictedCoefficient f N)
abbrev targetRingTensor := rightTensorGroup.{uS, max uR uS v} S N

/-- The actual cycle map of the two regular tensor presentation differentials. -/
def principalTensorCycleRingMap :
    kernel ((sourceRingTensor f N).map (leftMultiplication.{uR, max uR uS v} R a)) ⟶
      kernel ((targetRingTensor.{uR, uS, v} (S := S) N).map
        (leftMultiplication.{uS, max uR uS v} S (f a))) :=
  kernel.map _ _ (regularTensorRingMap f N) (regularTensorRingMap f N)
    (regularTensorRingMap_differential f N a)

instance principalTensorCycleRingMap_isIso : IsIso (principalTensorCycleRingMap f N a) := by
  dsimp only [principalTensorCycleRingMap]
  infer_instance

/-- Transport the actual free-model cycle map by the original native connecting maps. -/
def principalRightTorChangeOfRings :
    ((sourceRingTensor f N).leftDerived 1).obj (quotient.{uR, max uR uS v} R a) ⟶
      ((targetRingTensor.{uR, uS, v} (S := S) N).leftDerived 1).obj
        (quotient.{uS, max uR uS v} S (f a)) :=
  (projectivePresentationFirstDerivedKernelIso (sourceRingTensor f N)
    (sequence.{uR, max uR uS v} R a) (sequence_shortExact R a ha)).hom ≫
      principalTensorCycleRingMap f N a ≫
        (projectivePresentationFirstDerivedKernelIso (targetRingTensor.{uR, uS, v} (S := S) N)
          (sequence.{uS, max uR uS v} S (f a)) (sequence_shortExact S (f a) hfa)).inv

instance principalRightTorChangeOfRings_isIso :
    IsIso (principalRightTorChangeOfRings f N a ha hfa) := by
  dsimp only [principalRightTorChangeOfRings]
  infer_instance

/-- The comparison retains the original connecting map into the first tensor term. -/
@[reassoc]
theorem principalRightTorChangeOfRings_delta :
    principalRightTorChangeOfRings f N a ha hfa ≫
        projectivePresentationDelta (targetRingTensor.{uR, uS, v} (S := S) N)
          (sequence.{uS, max uR uS v} S (f a)) (sequence_shortExact S (f a) hfa) =
      projectivePresentationDelta (sourceRingTensor f N)
        (sequence.{uR, max uR uS v} R a) (sequence_shortExact R a ha) ≫
          regularTensorRingMap f N := by
  rw [← projectivePresentationFirstDerivedKernelIso_hom_ι
    (targetRingTensor.{uR, uS, v} (S := S) N) (sequence.{uS, max uR uS v} S (f a))
    (sequence_shortExact S (f a) hfa)]
  simp only [principalRightTorChangeOfRings, Category.assoc, Iso.inv_hom_id_assoc,
    principalTensorCycleRingMap, kernel.map, kernel.lift_ι,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc]

/-- The scalar-annihilator map is literally the unchanged coefficient element. -/
def principalAnnihilatorRingIso :
    annihilatorGroup R a (ringMapRestrictedCoefficient f N) ≅ annihilatorGroup S (f a) N where
  hom := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨x.val, x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  inv := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨x.val, x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

@[reassoc (attr := simp)]
theorem principalAnnihilatorRingIso_hom_inclusion :
    (principalAnnihilatorRingIso f N a).hom ≫ annihilatorInclusion S N (f a) =
      annihilatorInclusion R (ringMapRestrictedCoefficient f N) a := by
  ext x
  rfl

@[reassoc]
theorem principalAnnihilatorRingIso_coefficient
    {N' : ModuleCat.{max uR uS v} S} (g : N ⟶ N') :
    annihilatorMap R a ((ModuleCat.restrictScalars f).map g) ≫
        (principalAnnihilatorRingIso f N' a).hom =
      (principalAnnihilatorRingIso f N a).hom ≫ annihilatorMap S (f a) g := by
  ext x
  rfl

/-- The two actual annihilator readers normalize the same derived comparison. -/
@[reassoc]
theorem principalRightTorChangeOfRings_annihilator :
    principalRightTorChangeOfRings f N a ha hfa ≫
        (principalRightTorOneIso.{uS, max uR uS v} S N (f a) hfa).hom =
      (principalRightTorOneIso.{uR, max uR uS v} R
        (ringMapRestrictedCoefficient f N) a ha).hom ≫
          (principalAnnihilatorRingIso f N a).hom := by
  apply (cancel_mono (annihilatorInclusion S N (f a))).1
  simp only [Category.assoc, principalRightTorOneIso_hom_inclusion,
    principalAnnihilatorRingIso_hom_inclusion]
  change principalRightTorChangeOfRings f N a ha hfa ≫
      (projectivePresentationDelta (targetRingTensor.{uR, uS, v} (S := S) N)
        (sequence.{uS, max uR uS v} S (f a)) (sequence_shortExact S (f a) hfa) ≫
          (regularRightTensorUnitIso.{uS, max uR uS v} S N).hom) =
    (projectivePresentationDelta (sourceRingTensor f N)
      (sequence.{uR, max uR uS v} R a) (sequence_shortExact R a ha) ≫
        (regularRightTensorUnitIso.{uR, max uR uS v} R
          (ringMapRestrictedCoefficient f N)).hom)
  simp only [principalRightTorChangeOfRings_delta_assoc, regularTensorRingMap_unit]

@[reassoc]
theorem principalRightTorChangeOfRings_coefficient
    {N' : ModuleCat.{max uR uS v} S} (g : N ⟶ N') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map
        ((ModuleCat.restrictScalars f).map g)) 1).app
      (quotient.{uR, max uR uS v} R a) ≫ principalRightTorChangeOfRings f N' a ha hfa =
    principalRightTorChangeOfRings f N a ha hfa ≫
      (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor S).flip.map g) 1).app
        (quotient.{uS, max uR uS v} S (f a)) := by
  apply (cancel_mono (principalRightTorOneIso.{uS, max uR uS v} S N' (f a) hfa).hom).1
  simp only [Category.assoc, principalRightTorChangeOfRings_annihilator,
    principalRightTorChangeOfRings_annihilator_assoc,
    principalRightTorOneIso_coefficient, principalRightTorOneIso_coefficient_assoc,
    principalAnnihilatorRingIso_coefficient]

theorem sourceRingModel_d_one_zero :
    (((sourceRingTensor f N).mapHomologicalComplex (.down ℕ)).obj
      (projectiveResolution.{uR, max uR uS v} R a ha).complex).d 1 0 =
      (sourceRingTensor f N).map (leftMultiplication.{uR, max uR uS v} R a) := by
  change (sourceRingTensor f N).map
    ((projectiveResolution.{uR, max uR uS v} R a ha).complex.d 1 0) = _
  rw [projectiveResolution_d_one_zero]

theorem targetRingModel_d_one_zero :
    (((targetRingTensor.{uR, uS, v} (S := S) N).mapHomologicalComplex (.down ℕ)).obj
      (projectiveResolution.{uS, max uR uS v} S (f a) hfa).complex).d 1 0 =
      (targetRingTensor.{uR, uS, v} (S := S) N).map
        (leftMultiplication.{uS, max uR uS v} S (f a)) := by
  change (targetRingTensor.{uR, uS, v} (S := S) N).map
    ((projectiveResolution.{uS, max uR uS v} S (f a) hfa).complex.d 1 0) = _
  rw [projectiveResolution_d_one_zero]

end ModuleCat.RegularElement

namespace ModuleCat.RegularElement

universe uR uS w t

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)
  (a : R) (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a))

/-- An original coefficient module retains its own universe before the canonical common lift. -/
def principalRightTorChangeOfRingsAt (N : ModuleCat.{w} S) :
    let L := ModuleCat.uliftFunctor.{max uR uS w t, w} S
    ((rightTensorGroup.{uR, max uR uS w t} R
      ((ModuleCat.restrictScalars f).obj (L.obj N))).leftDerived 1).obj
        (quotient.{uR, max uR uS w t} R a) ⟶
      ((rightTensorGroup.{uS, max uR uS w t} S (L.obj N)).leftDerived 1).obj
        (quotient.{uS, max uR uS w t} S (f a)) :=
  principalRightTorChangeOfRings.{uR, uS, max w t} f
    ((ModuleCat.uliftFunctor.{max uR uS w t, w} S).obj N) a ha hfa

@[reassoc]
theorem principalRightTorChangeOfRingsAt_coefficient
    {N N' : ModuleCat.{w} S} (g : N ⟶ N') :
    let L := ModuleCat.uliftFunctor.{max uR uS w t, w} S
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map
      ((ModuleCat.restrictScalars f).map (L.map g))) 1).app
        (quotient.{uR, max uR uS w t} R a) ≫
          principalRightTorChangeOfRingsAt.{uR, uS, w, t} f a ha hfa N' =
      principalRightTorChangeOfRingsAt.{uR, uS, w, t} f a ha hfa N ≫
        (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor S).flip.map
          (L.map g)) 1).app (quotient.{uS, max uR uS w t} S (f a)) :=
  principalRightTorChangeOfRings_coefficient.{uR, uS, max w t} f
    ((ModuleCat.uliftFunctor.{max uR uS w t, w} S).obj N) a ha hfa
      ((ModuleCat.uliftFunctor.{max uR uS w t, w} S).map g)

end ModuleCat.RegularElement
