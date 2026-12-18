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
  (ringMapRestrictedCoefficient.{uR, uS, v} f N)
abbrev targetRingTensor := rightTensorGroup.{uS, max uR uS v} S N

/-- The actual cycle map of the two regular tensor presentation differentials. -/
def principalTensorCycleRingMap :
    kernel ((sourceRingTensor.{uR, uS, v} f N).map (leftMultiplication.{uR, max uR uS v} R a)) ⟶
      kernel ((targetRingTensor.{uR, uS, v} (S := S) N).map
        (leftMultiplication.{uS, max uR uS v} S (f a))) :=
  kernel.map _ _ (regularTensorRingMap.{uR, uS, v} f N) (regularTensorRingMap.{uR, uS, v} f N)
    (regularTensorRingMap_differential.{uR, uS, v} f N a)

instance principalTensorCycleRingMap_isIso :
    IsIso (principalTensorCycleRingMap.{uR, uS, v} f N a) := by
  dsimp only [principalTensorCycleRingMap.{uR, uS, v}]
  infer_instance

/-- Transport the actual free-model cycle map by the original native connecting maps. -/
def principalRightTorChangeOfRings :
    ((sourceRingTensor.{uR, uS, v} f N).leftDerived 1).obj (quotient.{uR, max uR uS v} R a) ⟶
      ((targetRingTensor.{uR, uS, v} (S := S) N).leftDerived 1).obj
        (quotient.{uS, max uR uS v} S (f a)) := by
  letI : Projective (sequence.{uR, max uR uS v} R a).X₁ := by
    change Projective (rightRegular.{uR, max uR uS v} R)
    infer_instance
  letI : Projective (sequence.{uR, max uR uS v} R a).X₂ := by
    change Projective (rightRegular.{uR, max uR uS v} R)
    infer_instance
  letI : Projective (sequence.{uS, max uR uS v} S (f a)).X₁ := by
    change Projective (rightRegular.{uS, max uR uS v} S)
    infer_instance
  letI : Projective (sequence.{uS, max uR uS v} S (f a)).X₂ := by
    change Projective (rightRegular.{uS, max uR uS v} S)
    infer_instance
  exact (projectivePresentationFirstDerivedKernelIso (sourceRingTensor.{uR, uS, v} f N)
    (sequence.{uR, max uR uS v} R a) (sequence_shortExact.{uR, max uR uS v} R a ha)).hom ≫
      principalTensorCycleRingMap.{uR, uS, v} f N a ≫
        (projectivePresentationFirstDerivedKernelIso (targetRingTensor.{uR, uS, v} (S := S) N)
          (sequence.{uS, max uR uS v} S (f a))
          (sequence_shortExact.{uS, max uR uS v} S (f a) hfa)).inv

instance principalRightTorChangeOfRings_isIso :
    IsIso (principalRightTorChangeOfRings.{uR, uS, v} f N a ha hfa) := by
  dsimp only [principalRightTorChangeOfRings.{uR, uS, v}]
  infer_instance

/-- The comparison retains the original connecting map into the first tensor term. -/
@[reassoc]
theorem principalRightTorChangeOfRings_delta :
    principalRightTorChangeOfRings.{uR, uS, v} f N a ha hfa ≫
        projectivePresentationDelta (targetRingTensor.{uR, uS, v} (S := S) N)
          (sequence.{uS, max uR uS v} S (f a)) (sequence_shortExact.{uS, max uR uS v} S (f a) hfa) =
      projectivePresentationDelta (sourceRingTensor.{uR, uS, v} f N)
        (sequence.{uR, max uR uS v} R a) (sequence_shortExact.{uR, max uR uS v} R a ha) ≫
          regularTensorRingMap.{uR, uS, v} f N := by
  letI : Projective (sequence.{uR, max uR uS v} R a).X₁ := by
    change Projective (rightRegular.{uR, max uR uS v} R)
    infer_instance
  letI : Projective (sequence.{uR, max uR uS v} R a).X₂ := by
    change Projective (rightRegular.{uR, max uR uS v} R)
    infer_instance
  letI : Projective (sequence.{uS, max uR uS v} S (f a)).X₁ := by
    change Projective (rightRegular.{uS, max uR uS v} S)
    infer_instance
  letI : Projective (sequence.{uS, max uR uS v} S (f a)).X₂ := by
    change Projective (rightRegular.{uS, max uR uS v} S)
    infer_instance
  rw [← projectivePresentationFirstDerivedKernelIso_hom_ι
    (targetRingTensor.{uR, uS, v} (S := S) N) (sequence.{uS, max uR uS v} S (f a))
    (sequence_shortExact.{uS, max uR uS v} S (f a) hfa)]
  simp only [principalRightTorChangeOfRings.{uR, uS, v}, Category.assoc, Iso.inv_hom_id_assoc,
    principalTensorCycleRingMap.{uR, uS, v}, kernel.map, kernel.lift_ι,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc]

/-- The scalar-annihilator map is literally the unchanged coefficient element. -/
def principalAnnihilatorRingIso :
    annihilatorGroup.{uR, max uR uS v} R a
        (ringMapRestrictedCoefficient.{uR, uS, v} f N) ≅
      annihilatorGroup.{uS, max uR uS v} S (f a) N where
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
    (principalAnnihilatorRingIso.{uR, uS, v} f N a).hom ≫
        annihilatorInclusion.{uS, max uR uS v} S N (f a) =
      annihilatorInclusion.{uR, max uR uS v} R
        (ringMapRestrictedCoefficient.{uR, uS, v} f N) a := by
  ext x
  rfl

@[reassoc]
theorem principalAnnihilatorRingIso_coefficient
    {N' : ModuleCat.{max uR uS v} S} (g : N ⟶ N') :
    annihilatorMap.{uR, max uR uS v} R a ((ModuleCat.restrictScalars f).map g) ≫
        (principalAnnihilatorRingIso.{uR, uS, v} f N' a).hom =
      (principalAnnihilatorRingIso.{uR, uS, v} f N a).hom ≫
        annihilatorMap.{uS, max uR uS v} S (f a) g := by
  ext x
  rfl

/-- The two actual annihilator readers normalize the same derived comparison. -/
@[reassoc]
theorem principalRightTorChangeOfRings_annihilator :
    principalRightTorChangeOfRings.{uR, uS, v} f N a ha hfa ≫
        (principalRightTorOneIso.{uS, max uR uS v} S N (f a) hfa).hom =
      (principalRightTorOneIso.{uR, max uR uS v} R
        (ringMapRestrictedCoefficient.{uR, uS, v} f N) a ha).hom ≫
          (principalAnnihilatorRingIso.{uR, uS, v} f N a).hom := by
  apply (cancel_mono (annihilatorInclusion.{uS, max uR uS v} S N (f a))).1
  simp only [Category.assoc, principalRightTorOneIso_hom_inclusion.{uR, max uR uS v},
    principalRightTorOneIso_hom_inclusion.{uS, max uR uS v},
    principalAnnihilatorRingIso_hom_inclusion.{uR, uS, v}]
  change principalRightTorChangeOfRings.{uR, uS, v} f N a ha hfa ≫
      (projectivePresentationDelta (targetRingTensor.{uR, uS, v} (S := S) N)
        (sequence.{uS, max uR uS v} S (f a)) (sequence_shortExact.{uS, max uR uS v} S (f a) hfa) ≫
          (regularRightTensorUnitIso.{uS, max uR uS v} S N).hom) =
    (projectivePresentationDelta (sourceRingTensor.{uR, uS, v} f N)
      (sequence.{uR, max uR uS v} R a) (sequence_shortExact.{uR, max uR uS v} R a ha) ≫
        (regularRightTensorUnitIso.{uR, max uR uS v} R
          (ringMapRestrictedCoefficient.{uR, uS, v} f N)).hom)
  simp only [principalRightTorChangeOfRings_delta_assoc.{uR, uS, v},
    regularTensorRingMap_unit.{uR, uS, v}]

@[reassoc]
theorem principalRightTorChangeOfRings_coefficient
    {N' : ModuleCat.{max uR uS v} S} (g : N ⟶ N') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor.{uR, max uR uS v} R).flip.map
        ((ModuleCat.restrictScalars f).map g)) 1).app
      (quotient.{uR, max uR uS v} R a) ≫ principalRightTorChangeOfRings.{uR, uS, v} f N' a ha hfa =
    principalRightTorChangeOfRings.{uR, uS, v} f N a ha hfa ≫
      (NatTrans.leftDerived
        ((ModuleCat.BalancedTensor.groupBifunctor.{uS, max uR uS v} S).flip.map g) 1).app
        (quotient.{uS, max uR uS v} S (f a)) := by
  apply (cancel_mono (principalRightTorOneIso.{uS, max uR uS v} S N' (f a) hfa).hom).1
  simp only [Category.assoc, principalRightTorChangeOfRings_annihilator.{uR, uS, v},
    principalRightTorChangeOfRings_annihilator_assoc.{uR, uS, v},
    principalRightTorOneIso_coefficient.{uR, max uR uS v},
    principalRightTorOneIso_coefficient.{uS, max uR uS v},
    principalRightTorOneIso_coefficient_assoc.{uR, max uR uS v},
    principalRightTorOneIso_coefficient_assoc.{uS, max uR uS v},
    principalAnnihilatorRingIso_coefficient.{uR, uS, v}]

theorem sourceRingModel_d_one_zero :
    (((sourceRingTensor.{uR, uS, v} f N).mapHomologicalComplex (.down ℕ)).obj
      (projectiveResolution.{uR, max uR uS v} R a ha).complex).d 1 0 =
      (sourceRingTensor.{uR, uS, v} f N).map (leftMultiplication.{uR, max uR uS v} R a) := by
  change (sourceRingTensor.{uR, uS, v} f N).map
    ((projectiveResolution.{uR, max uR uS v} R a ha).complex.d 1 0) = _
  rw [projectiveResolution_d_one_zero.{uR, max uR uS v}] <;> rfl

theorem targetRingModel_d_one_zero :
    (((targetRingTensor.{uR, uS, v} (S := S) N).mapHomologicalComplex (.down ℕ)).obj
      (projectiveResolution.{uS, max uR uS v} S (f a) hfa).complex).d 1 0 =
      (targetRingTensor.{uR, uS, v} (S := S) N).map
        (leftMultiplication.{uS, max uR uS v} S (f a)) := by
  change (targetRingTensor.{uR, uS, v} (S := S) N).map
    ((projectiveResolution.{uS, max uR uS v} S (f a) hfa).complex.d 1 0) = _
  rw [projectiveResolution_d_one_zero.{uS, max uR uS v}] <;> rfl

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
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor.{uR, max uR uS w t} R).flip.map
      ((ModuleCat.restrictScalars f).map (L.map g))) 1).app
        (quotient.{uR, max uR uS w t} R a) ≫
          principalRightTorChangeOfRingsAt.{uR, uS, w, t} f a ha hfa N' =
      principalRightTorChangeOfRingsAt.{uR, uS, w, t} f a ha hfa N ≫
        (NatTrans.leftDerived
          ((ModuleCat.BalancedTensor.groupBifunctor.{uS, max uR uS w t} S).flip.map
          (L.map g)) 1).app (quotient.{uS, max uR uS w t} S (f a)) :=
  principalRightTorChangeOfRings_coefficient.{uR, uS, max w t} f
    ((ModuleCat.uliftFunctor.{max uR uS w t, w} S).obj N) a ha hfa
      ((ModuleCat.uliftFunctor.{max uR uS w t, w} S).map g)

end ModuleCat.RegularElement
