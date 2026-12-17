/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularRightTensorUnit
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectivePresentationDeltaKernel
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Principal right-quotient Tor and the scalar annihilator

For an arbitrary ring `R`, a left-regular scalar `a` gives Main's actual
projective presentation of the right quotient `R/aR`. The existing balanced
tensor functor with a left coefficient module has first left-derived group
canonically isomorphic to the additive scalar annihilator of that module.
The comparison is normalized by the actual native connecting map.

The coefficient module is arbitrary. Its projectivity, flatness and scalar
regularity are not inputs. Coefficient maps preserve the same annihilator
and derived class. Original coefficient and ring universes are independent;
the `At` interface lifts the coefficient module to their common height.
We use the existing balanced tensor functor and existing left-derived
functor, without defining a second Tor functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R] (N : ModuleCat.{max u v} R)

def annihilatorInclusion (a : R) : annihilatorGroup R a N ⟶ coefficientGroup R N :=
  AddCommGrpCat.ofHom (AddSubgroup.subtype (coefficientAction R a N).ker)

instance annihilatorInclusion_mono (a : R) : Mono (annihilatorInclusion R N a) :=
  (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective

@[reassoc]
theorem annihilatorInclusion_naturality (a : R) {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    annihilatorMap R a g ≫ annihilatorInclusion R N' a =
      annihilatorInclusion R N a ≫
        (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}).map g := by
  ext x
  rfl

/-- The first derived group of the existing tensor functor is the actual scalar annihilator. -/
def principalRightTorOneIso (a : R) (ha : IsLeftRegular a) :
    ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R a) ≅
      annihilatorGroup R a N := by
  letI : Projective (sequence.{u, v} R a).X₁ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  letI : Projective (sequence.{u, v} R a).X₂ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  exact projectivePresentationFirstDerivedKernelIso (rightTensorGroup.{u, v} R N)
      (sequence.{u, v} R a) (sequence_shortExact.{u, v} R a ha) ≪≫
    kernel.mapIso ((rightTensorGroup.{u, v} R N).map (leftMultiplication.{u, v} R a))
      (AddCommGrpCat.ofHom (coefficientAction R a N))
      (regularRightTensorUnitIso.{u, v} R N) (regularRightTensorUnitIso.{u, v} R N)
      (regularRightTensorUnitIso_leftMultiplication.{u, v} R N a) ≪≫
    AddCommGrpCat.kernelIsoKer (AddCommGrpCat.ofHom (coefficientAction R a N))

@[reassoc]
theorem principalRightTorOneIso_hom_inclusion (a : R) (ha : IsLeftRegular a) :
    (principalRightTorOneIso.{u, v} R N a ha).hom ≫ annihilatorInclusion R N a =
      LDdelta (rightTensorGroup.{u, v} R N) 0 (sequence.{u, v} R a)
        (sequence_shortExact.{u, v} R a ha) ≫
          (rightTensorGroup.{u, v} R N).fromLeftDerivedZero.app (rightRegular.{u, v} R) ≫
            (regularRightTensorUnitIso.{u, v} R N).hom := by
  letI : Projective (sequence.{u, v} R a).X₁ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  letI : Projective (sequence.{u, v} R a).X₂ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  dsimp only [principalRightTorOneIso, annihilatorInclusion, Iso.trans]
  simp only [Category.assoc]
  have hs : (rightTensorGroup.{u, v} R N).map (sequence.{u, v} R a).f ≫
      (regularRightTensorUnitIso.{u, v} R N).hom =
      (regularRightTensorUnitIso.{u, v} R N).hom ≫ 
        AddCommGrpCat.ofHom (coefficientAction R a N) := by
    change (rightTensorGroup.{u, v} R N).map (leftMultiplication.{u, v} R a) ≫ _ = _
    exact regularRightTensorUnitIso_leftMultiplication.{u, v} R N a
  let e₁ : (rightTensorGroup.{u, v} R N).obj (sequence.{u, v} R a).X₁ ≅
      AddCommGrpCat.of (↑N) := regularRightTensorUnitIso.{u, v} R N
  let e₂ : (rightTensorGroup.{u, v} R N).obj (sequence.{u, v} R a).X₂ ≅
      AddCommGrpCat.of (↑N) := regularRightTensorUnitIso.{u, v} R N
  have hs' : (rightTensorGroup.{u, v} R N).map (sequence.{u, v} R a).f ≫ e₂.hom =
      e₁.hom ≫ AddCommGrpCat.ofHom (coefficientAction R a N) := hs
  change
    (projectivePresentationFirstDerivedKernelIso (rightTensorGroup.{u, v} R N)
        (sequence.{u, v} R a) (sequence_shortExact.{u, v} R a ha)).hom ≫
      (kernel.mapIso ((rightTensorGroup.{u, v} R N).map (sequence.{u, v} R a).f)
        (AddCommGrpCat.ofHom (coefficientAction R a N))
        e₁ e₂ hs').hom ≫
      (AddCommGrpCat.kernelIsoKer (AddCommGrpCat.ofHom (coefficientAction R a N))).hom ≫
        AddCommGrpCat.ofHom ((coefficientAction R a N).ker.subtype) =
    projectivePresentationDelta (rightTensorGroup.{u, v} R N)
      (sequence.{u, v} R a) (sequence_shortExact.{u, v} R a ha) ≫ e₁.hom
  rw [AddCommGrpCat.kernelIsoKer_hom_comp_subtype,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc]

/-- The inverse class retains the same original connecting reader. -/
@[reassoc]
theorem principalRightTorOneIso_inv_connecting (a : R) (ha : IsLeftRegular a) :
    (principalRightTorOneIso.{u, v} R N a ha).inv ≫
        LDdelta (rightTensorGroup.{u, v} R N) 0 (sequence.{u, v} R a)
          (sequence_shortExact.{u, v} R a ha) ≫
            (rightTensorGroup.{u, v} R N).fromLeftDerivedZero.app (rightRegular.{u, v} R) ≫
              (regularRightTensorUnitIso.{u, v} R N).hom = annihilatorInclusion R N a := by
  calc
    _ = (principalRightTorOneIso.{u, v} R N a ha).inv ≫
        ((principalRightTorOneIso.{u, v} R N a ha).hom ≫ annihilatorInclusion R N a) :=
      congrArg (fun f => (principalRightTorOneIso.{u, v} R N a ha).inv ≫ f)
        (principalRightTorOneIso_hom_inclusion.{u, v} R N a ha).symm
    _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Actual coefficient maps intertwine the connecting-normalized principal computation. -/
@[reassoc]
theorem principalRightTorOneIso_coefficient (a : R) (ha : IsLeftRegular a)
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{u, v} R a) ≫ (principalRightTorOneIso.{u, v} R N' a ha).hom =
      (principalRightTorOneIso.{u, v} R N a ha).hom ≫ annihilatorMap R a g := by
  let α : rightTensorGroup.{u, v} R N ⟶ rightTensorGroup.{u, v} R N' :=
    (ModuleCat.BalancedTensor.groupBifunctor R).flip.map g
  let S := sequence.{u, v} R a
  let hS := sequence_shortExact.{u, v} R a ha
  letI : Projective S.X₁ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  letI : Projective S.X₂ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  have hd : (α.leftDerived 1).app S.X₃ ≫
      projectivePresentationDelta (rightTensorGroup.{u, v} R N') S hS =
    projectivePresentationDelta (rightTensorGroup.{u, v} R N) S hS ≫ α.app S.X₁ :=
    projectivePresentationDelta_coefficient (rightTensorGroup.{u, v} R N) S hS α
  have hu : α.app S.X₁ ≫ (regularRightTensorUnitIso.{u, v} R N').hom =
      (regularRightTensorUnitIso.{u, v} R N).hom ≫
        (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}).map g :=
    regularRightTensorUnitIso_coefficient.{u, v} R N g
  apply (cancel_mono (annihilatorInclusion R N' a)).1
  simp only [Category.assoc, principalRightTorOneIso_hom_inclusion,
    principalRightTorOneIso_hom_inclusion_assoc,
    annihilatorInclusion_naturality]
  change (α.leftDerived 1).app S.X₃ ≫
      (projectivePresentationDelta (rightTensorGroup.{u, v} R N') S hS ≫
        (regularRightTensorUnitIso.{u, v} R N').hom) =
    (projectivePresentationDelta (rightTensorGroup.{u, v} R N) S hS ≫
      (regularRightTensorUnitIso.{u, v} R N).hom) ≫
        (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}).map g
  calc
    _ = ((α.leftDerived 1).app S.X₃ ≫
        projectivePresentationDelta (rightTensorGroup.{u, v} R N') S hS) ≫
          (regularRightTensorUnitIso.{u, v} R N').hom := (Category.assoc _ _ _).symm
    _ = (projectivePresentationDelta (rightTensorGroup.{u, v} R N) S hS ≫ α.app S.X₁) ≫
        (regularRightTensorUnitIso.{u, v} R N').hom :=
      congrArg (fun f : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj S.X₃ ⟶
          (rightTensorGroup.{u, v} R N').obj S.X₁ =>
            f ≫ (regularRightTensorUnitIso.{u, v} R N').hom) hd
    _ = projectivePresentationDelta (rightTensorGroup.{u, v} R N) S hS ≫
        (α.app S.X₁ ≫ (regularRightTensorUnitIso.{u, v} R N').hom) := Category.assoc _ _ _
    _ = projectivePresentationDelta (rightTensorGroup.{u, v} R N) S hS ≫
        ((regularRightTensorUnitIso.{u, v} R N).hom ≫
          (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}).map g) :=
      congrArg (fun f : (rightTensorGroup.{u, v} R N).obj S.X₁ ⟶ coefficientGroup R N' =>
        projectivePresentationDelta (rightTensorGroup.{u, v} R N) S hS ≫ f) hu
    _ = _ := (Category.assoc _ _ _).symm

/-- Higher derived tensor groups vanish for this regular-scalar quotient over any ring. -/
theorem isZero_principalRightTensor_leftDerived_succ_succ (a : R) (ha : IsLeftRegular a)
    (n : ℕ) : IsZero
    (((rightTensorGroup.{u, v} R N).leftDerived (n + 2)).obj (quotient.{u, v} R a)) := by
  letI : Projective (sequence.{u, v} R a).X₁ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  letI : Projective (sequence.{u, v} R a).X₂ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  exact isZero_leftDerived_projectivePresentation_succ_succ (rightTensorGroup.{u, v} R N)
    (sequence.{u, v} R a) (sequence_shortExact.{u, v} R a ha) n

/-- An actual annihilated coefficient gives its canonical first derived class. -/
def principalRightTorOneClass (a : R) (ha : IsLeftRegular a) (n : N) (hn : a • n = 0) :
    ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R a) :=
  (principalRightTorOneIso.{u, v} R N a ha).inv.hom ⟨n, hn⟩

theorem principalRightTorOneClass_read (a : R) (ha : IsLeftRegular a) (n : N)
    (hn : a • n = 0) : (principalRightTorOneIso.{u, v} R N a ha).hom.hom
      (principalRightTorOneClass.{u, v} R N a ha n hn) = ⟨n, hn⟩ := by
  have h := congrArg (fun f : annihilatorGroup R a N ⟶ annihilatorGroup R a N => f.hom)
    (principalRightTorOneIso.{u, v} R N a ha).inv_hom_id
  simpa only [principalRightTorOneClass, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id,
    AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using DFunLike.congr_fun h ⟨n, hn⟩

theorem principalRightTorOneClass_ne_zero (a : R) (ha : IsLeftRegular a) (n : N)
    (hn : a • n = 0) (hne : n ≠ 0) : principalRightTorOneClass.{u, v} R N a ha n hn ≠ 0 := by
  intro h
  have he := principalRightTorOneClass_read.{u, v} R N a ha n hn
  rw [h, map_zero] at he
  exact hne (congrArg Subtype.val he).symm

@[simp]
theorem principalRightTorOneClass_zero (a : R) (ha : IsLeftRegular a) :
    principalRightTorOneClass.{u, v} R N a ha 0 (smul_zero _) = 0 := by
  change (principalRightTorOneIso.{u, v} R N a ha).inv.hom 0 = 0
  exact map_zero _

/-- A coefficient map carries the actual annihilated element and its canonical derived class. -/
theorem principalRightTorOneClass_coefficient (a : R) (ha : IsLeftRegular a) (n : N)
    (hn : a • n = 0) {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{u, v} R a) (principalRightTorOneClass.{u, v} R N a ha n hn) =
      principalRightTorOneClass.{u, v} R N' a ha (g.hom n)
        (by rw [← g.hom.map_smul, hn, map_zero]) := by
  apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R N' a ha).hom).1
    (by infer_instance)
  change (principalRightTorOneIso.{u, v} R N' a ha).hom.hom
      (((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{u, v} R a)).hom (principalRightTorOneClass.{u, v} R N a ha n hn)) =
    (principalRightTorOneIso.{u, v} R N' a ha).hom.hom
      (principalRightTorOneClass.{u, v} R N' a ha (g.hom n) _)
  rw [principalRightTorOneClass_read]
  have h := congrArg (fun f :
      ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R a) ⟶
        annihilatorGroup R a N' => f.hom)
    (principalRightTorOneIso_coefficient.{u, v} R N a ha g)
  have he : (principalRightTorOneIso.{u, v} R N' a ha).hom.hom
      (((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{u, v} R a)).hom (principalRightTorOneClass.{u, v} R N a ha n hn)) =
      (annihilatorMap R a g).hom
        ((principalRightTorOneIso.{u, v} R N a ha).hom.hom
          (principalRightTorOneClass.{u, v} R N a ha n hn)) :=
    DFunLike.congr_fun h (principalRightTorOneClass.{u, v} R N a ha n hn)
  rw [principalRightTorOneClass_read] at he
  exact he

/-- The same computation for an original coefficient module in an independent universe. -/
def principalRightTorOneIsoAt (a : R) (ha : IsLeftRegular a) (M : ModuleCat.{w} R) :
    let L := ModuleCat.uliftFunctor.{max u w t, w} R
    ((rightTensorGroup.{u, max w t} R (L.obj M)).leftDerived 1).obj
        (quotient.{u, max w t} R a) ≅ annihilatorGroup R a (L.obj M) :=
  principalRightTorOneIso.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} R).obj M) a ha

/-- The universe lift carries an original coefficient map through the same canonical Iso. -/
@[reassoc]
theorem principalRightTorOneIsoAt_coefficient (a : R) (ha : IsLeftRegular a)
    {M M' : ModuleCat.{w} R} (g : M ⟶ M') :
    let L := ModuleCat.uliftFunctor.{max u w t, w} R
    letI : (rightTensorGroup.{u, max w t} R (L.obj M)).Additive :=
      rightTensorGroup_additive.{u, max w t} R (L.obj M)
    letI : (rightTensorGroup.{u, max w t} R (L.obj M')).Additive :=
      rightTensorGroup_additive.{u, max w t} R (L.obj M')
    (NatTrans.leftDerived (F := rightTensorGroup.{u, max w t} R (L.obj M))
      (G := rightTensorGroup.{u, max w t} R (L.obj M'))
      ((ModuleCat.BalancedTensor.groupBifunctor.{u, max u w t} R).flip.map (L.map g)) 1).app
        (quotient.{u, max w t} R a) ≫ (principalRightTorOneIsoAt.{u, w, t} R a ha M').hom =
      (principalRightTorOneIsoAt.{u, w, t} R a ha M).hom ≫ annihilatorMap R a (L.map g) := by
  let L := ModuleCat.uliftFunctor.{max u w t, w} R
  letI : (rightTensorGroup.{u, max w t} R (L.obj M)).Additive :=
    rightTensorGroup_additive.{u, max w t} R (L.obj M)
  letI : (rightTensorGroup.{u, max w t} R (L.obj M')).Additive :=
    rightTensorGroup_additive.{u, max w t} R (L.obj M')
  exact principalRightTorOneIso_coefficient.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} R).obj M) a ha
      ((ModuleCat.uliftFunctor.{max u w t, w} R).map g)

/-- Original coefficient modules may have different universes; their actual linear map is lifted. -/
@[reassoc]
theorem principalRightTorOneIsoAt_linearMap (a : R) (ha : IsLeftRegular a)
    {M : ModuleCat.{w} R} {M' : ModuleCat.{t} R} (g : M →ₗ[R] M') :
    let L := ModuleCat.uliftFunctor.{max u w t v, w} R
    let L' := ModuleCat.uliftFunctor.{max u w t v, t} R
    let gL : L.obj M ⟶ L'.obj M' := ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap))
    letI : (rightTensorGroup.{u, max w t v} R (L.obj M)).Additive :=
      rightTensorGroup_additive.{u, max w t v} R (L.obj M)
    letI : (rightTensorGroup.{u, max w t v} R (L'.obj M')).Additive :=
      rightTensorGroup_additive.{u, max w t v} R (L'.obj M')
    (NatTrans.leftDerived (F := rightTensorGroup.{u, max w t v} R (L.obj M))
      (G := rightTensorGroup.{u, max w t v} R (L'.obj M'))
      ((ModuleCat.BalancedTensor.groupBifunctor.{u, max u w t v} R).flip.map gL) 1).app
        (quotient.{u, max w t v} R a) ≫
          (principalRightTorOneIsoAt.{u, t, max w v} R a ha M').hom =
      (principalRightTorOneIsoAt.{u, w, max t v} R a ha M).hom ≫ annihilatorMap R a gL := by
  let L := ModuleCat.uliftFunctor.{max u w t v, w} R
  let L' := ModuleCat.uliftFunctor.{max u w t v, t} R
  letI : (rightTensorGroup.{u, max w t v} R (L.obj M)).Additive :=
    rightTensorGroup_additive.{u, max w t v} R (L.obj M)
  letI : (rightTensorGroup.{u, max w t v} R (L'.obj M')).Additive :=
    rightTensorGroup_additive.{u, max w t v} R (L'.obj M')
  exact principalRightTorOneIso_coefficient.{u, max w t v} R
    ((ModuleCat.uliftFunctor.{max u w t v, w} R).obj M) a ha
      (ModuleCat.ofHom
        (ULift.moduleEquiv.symm.toLinearMap.comp (g.comp ULift.moduleEquiv.toLinearMap)))

end ModuleCat.RegularElement
