/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackIteratedBaseChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-! Reduction from modulus 60 to 12 to 4 sends the nonzero square-zero point
`30` first to `6` and then to `2`. The two old factor coordinates are unequal. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackIteratedBaseChangeTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

local notation "carrierCone[" cone "]" =>
  (WidePullbackCone.mk (RingObjCat.Hom.hom (WidePullbackCone.base cone))
    (fun j ↦ RingObjCat.Hom.hom (WidePullbackCone.π cone j))
    (fun j ↦ congrArg RingObjCat.Hom.hom (WidePullbackCone.condition cone j)))

local notation "compare[" src "," dst "," changeData "," lim "]" =>
  (diskWideBaseChangeIso
    (fun j ↦ congrArg RingObjCat.Hom.hom (WidePullbackCone.condition src j)) lim
    (WideRingBaseChange.totalComm changeData) (WideRingBaseChange.totalLimit changeData)
    (WideRingBaseChange.factorComm changeData) (WideRingBaseChange.factorLimit changeData)
    (fun j ↦ congrArg RingObjCat.Hom.hom (WidePullbackCone.condition dst j))
    (fun j ↦ congrArg RingObjCat.Hom.hom (WideRingBaseChange.compatible changeData j)))

private abbrev internalObj (A : CommRingCat) := RingObjCat.mk (C := Type) A
private def internal {A B : CommRingCat} (f : A ⟶ B) : internalObj A ⟶ internalObj B where
  hom := ↾fun x ↦ f.hom x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.hom.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.hom.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.hom.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.hom.map_mul x.1 x.2) }

private abbrev D (A : CommRingCat) := firstOrderInfinitesimals (A : Type)

section Models

variable {J : Type} {B B' : CommRingCat} {A : J → CommRingCat} {f : ∀ j, A j ⟶ B}

private structure Model (f : ∀ j, A j ⟶ B) where
  point : CommRingCat
  base : point ⟶ B
  leg : ∀ j, point ⟶ A j
  condition : ∀ j, leg j ≫ f j = base

private abbrev Model.cone (m : Model f) : WidePullbackCone (fun j ↦ internal (f j)) :=
  WidePullbackCone.mk (internal m.base) (fun j ↦ internal (m.leg j)) (fun j ↦ by
    apply RingObjCat.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (m.condition j) x)

variable (f) in
private def compatibleRing : Subring (B × (∀ j, A j)) :=
  ⨅ j, RingHom.eqLocus (( (f j).hom.comp (Pi.evalRingHom (fun j ↦ A j) j)).comp
    (RingHom.snd B (∀ j, A j))) (RingHom.fst B (∀ j, A j))

private theorem compatible_mem (x : B × (∀ j, A j)) :
    x ∈ compatibleRing f ↔ ∀ j, f j (x.2 j) = x.1 := by
  simp only [compatibleRing, Subring.mem_iInf, RingHom.mem_eqLocus, RingHom.comp_apply]
  rfl

private def canonical (f : ∀ j, A j ⟶ B) : Model f where
  point := CommRingCat.of ↥(compatibleRing f)
  base := CommRingCat.ofHom ((RingHom.fst B (∀ j, A j)).comp (compatibleRing f).subtype)
  leg j := CommRingCat.ofHom ((Pi.evalRingHom (fun j ↦ A j) j).comp
    ((RingHom.snd B (∀ j, A j)).comp (compatibleRing f).subtype))
  condition j := by
    ext x
    exact (compatible_mem _).mp x.property j

private def canonicalLimit (f : ∀ j, A j ⟶ B) :
    IsLimit carrierCone[(canonical f).cone] := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    (compatible_mem _).mpr fun j ↦ congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hb)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ A j ↦ k x) (hp j))

variable (m : Model f) (g : B' ⟶ B)

private abbrev factorCone (j : J) := CommRingCat.pullbackCone (f j) g
private abbrev totalCone := CommRingCat.pullbackCone m.base g
private abbrev newLeg (j : J) := (factorCone (f := f) g j).snd

private abbrev changed : Model (newLeg (f := f) g) where
  point := (totalCone m g).pt
  base := (totalCone m g).snd
  leg j := CommRingCat.ofHom (by
    let pairs := ((m.leg j).hom.comp (totalCone m g).fst.hom).prod (totalCone m g).snd.hom
    refine pairs.codRestrict _ ?_
    intro x
    exact (ConcreteCategory.congr_hom (m.condition j) x.val.1).trans x.property)
  condition _ := rfl

private abbrev changedData : WideRingBaseChange m.cone (changed m g).cone (internal g) where
  total := internal (totalCone m g).fst
  factor j := internal (factorCone (f := f) g j).fst
  totalComm := ConcreteCategory.hom_ext _ _ fun x ↦ x.property
  factorComm _ := ConcreteCategory.hom_ext _ _ fun x ↦ x.property
  totalLimit := (Types.pullbackLimitCone (internal m.base).hom (internal g).hom).isLimit
  factorLimit j := (Types.pullbackLimitCone (internal (f j)).hom (internal g).hom).isLimit
  compatible _ := RingObjCat.hom_ext rfl

private def changedLimit (hm : IsLimit carrierCone[m.cone]) :
    IsLimit carrierCone[(changed m g).cone] := by
  let old (s : WidePullbackCone (fun j ↦ (internal (newLeg (f := f) g j)).hom)) : s.pt ⟶ m.point :=
    WidePullbackCone.IsLimit.lift hm (s.base ≫ (internal g).hom)
      (fun j ↦ s.π j ≫ (internal (factorCone (f := f) g j).fst).hom) (by
        intro j
        have hc : (internal (factorCone (f := f) g j).fst).hom ≫ (internal (f j)).hom =
            (internal (newLeg (f := f) g j)).hom ≫ (internal g).hom :=
          (changedData m g).factorComm j
        rw [Category.assoc, hc, ← Category.assoc, s.condition])
  have hb (s) : old s ≫ (internal m.base).hom = s.base ≫ (internal g).hom :=
    WidePullbackCone.IsLimit.lift_base hm _ _ _
  have hp (s) (j : J) : old s ≫ (internal (m.leg j)).hom =
      s.π j ≫ (internal (factorCone (f := f) g j).fst).hom :=
    WidePullbackCone.IsLimit.lift_π hm _ _ _ j
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(old s x, s.base x),
    congrArg (fun h : s.pt ⟶ B ↦ h x) (hb s)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun h : s.pt ⟶ A j ↦ h x) (hp s j))
      (congrArg (fun h : s.pt ⟶ B' ↦ h x) (s.condition j)).symm
  · intro s v hs hs'
    change s.pt ⟶ ((changed m g).point : Type) at v
    change v ≫ (internal (changed m g).base).hom = s.base at hs
    change ∀ j, v ≫ (internal ((changed m g).leg j)).hom = s.π j at hs'
    have hv : v ≫ (internal (totalCone m g).fst).hom = old s := by
      apply WidePullbackCone.IsLimit.hom_ext hm
      · change (v ≫ (internal (totalCone m g).fst).hom) ≫ (internal m.base).hom =
          old s ≫ (internal m.base).hom
        have hc : (internal (totalCone m g).fst).hom ≫ (internal m.base).hom =
            (internal (changed m g).base).hom ≫ (internal g).hom := (changedData m g).totalComm
        rw [Category.assoc, hc, ← Category.assoc, hb]
        exact congrArg (· ≫ (internal g).hom) hs
      · intro j
        change (v ≫ (internal (totalCone m g).fst).hom) ≫ (internal (m.leg j)).hom =
          old s ≫ (internal (m.leg j)).hom
        rw [Category.assoc, hp]
        have h : (internal (totalCone m g).fst).hom ≫ (internal (m.leg j)).hom =
            (internal ((changed m g).leg j)).hom ≫
              (internal (factorCone (f := f) g j).fst).hom := rfl
        rw [h, ← Category.assoc]
        exact congrArg (· ≫ (internal (factorCone (f := f) g j).fst).hom) (hs' j)
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun h : s.pt ⟶ m.point ↦ h x) hv)
      (congrArg (fun h : s.pt ⟶ B' ↦ h x) hs)

end Models

private abbrev B₀ := CommRingCat.of (ZMod 4)
private abbrev B₁ := CommRingCat.of (ZMod 12)
private abbrev B₂ := CommRingCat.of (ZMod 60)
private abbrev A₀ := CommRingCat.of (ZMod 36)
private abbrev g₁ : B₁ ⟶ B₀ := CommRingCat.ofHom (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4))
private abbrev g₂ : B₂ ⟶ B₁ := CommRingCat.ofHom (ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12))
private abbrev f₀ {J : Type} (_ : J) : A₀ ⟶ B₀ :=
  CommRingCat.ofHom (ZMod.castHom (by decide : 4 ∣ 36) (ZMod 4))

private abbrev m₀ (J : Type) := canonical (f₀ (J := J))
private abbrev m₁ (J : Type) := changed (m₀ J) g₁
private abbrev m₂ (J : Type) := changed (m₁ J) g₂
private abbrev m₃ (J : Type) := changed (m₀ J) (g₂ ≫ g₁)
private abbrev z₁ (J : Type) := changedData (m₀ J) g₁
private abbrev z₂ (J : Type) := changedData (m₁ J) g₂
private abbrev z₃ (J : Type) : WideRingBaseChange (m₀ J).cone (m₃ J).cone
    (internal g₂ ≫ internal g₁) := changedData (m₀ J) (g₂ ≫ g₁)
private abbrev lim₀ (J : Type) := canonicalLimit (f₀ (J := J))
private abbrev lim₁ (J : Type) := changedLimit (m₀ J) g₁ (lim₀ J)

private abbrev f₂ {J : Type} (j : J) := newLeg (f := newLeg (f := f₀) g₁) g₂ j
private abbrev fs₀ {J : Type} (j : J) := map (internal (f₀ j)).hom
private abbrev fs₂ {J : Type} (j : J) := map (internal (f₂ j)).hom
private abbrev A₂ (J : Type) := (factorCone (f := newLeg (f := f₀ (J := J)) g₁) g₂)
private abbrev Q₂ (J : Type) := widePullback (D B₂) (fun j ↦ D ((A₂ J j).pt)) fs₂

private def point {A : CommRingCat} (x : A) (hs : x * x = 0) : Unit ⟶ D A :=
  lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ fun _ ↦ hs)

private theorem sq₁ : (6 : B₁) * 6 = 0 := by decide
private theorem sq₂ : (30 : B₂) * 30 = 0 := by decide
private def finalPoint := point 30 sq₂

section Readbacks

variable {J : Type} (values : J → A₀) (sq : ∀ j, values j * values j = 0)
  (agree : ∀ j, f₀ j (values j) = g₁ 6)

private def stageOneValue (j : J) : (factorCone (f := f₀) g₁ j).pt :=
  ⟨(values j, 6), agree j⟩
private def stageTwoValue (j : J) : (A₂ J j).pt :=
  ⟨(stageOneValue values agree j, 30), (by decide : (6 : ZMod 12) = g₂ 30)⟩
include sq in
private theorem stageTwoSq (j : J) :
    stageTwoValue values agree j * stageTwoValue values agree j = 0 :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (sq j) sq₁)) sq₂)

private def input : Unit ⟶ Q₂ J := WidePullback.lift finalPoint
  (fun j ↦ point (stageTwoValue values agree j) (stageTwoSq values sq agree j)) (by
    intro j
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, finalPoint, point, lift_ι, lift_ι_assoc]
    rfl)

private abbrev directPath (J : Type) := diskWideBaseChangePasteMap (z₁ J) (z₂ J) (z₃ J) ≫
  (compare[(m₀ J).cone, (m₃ J).cone, z₃ J, lim₀ J]).hom
private abbrev iteratedPath (J : Type) := diskWideIteratedBaseChangeHom
  (z₁ J) (z₂ J) (lim₀ J) (lim₁ J)

private abbrev b₀ (J : Type) := WidePullback.base (fs₀ (J := J))
private abbrev b₁ (J : Type) := WidePullback.base
  (fun j : J ↦ map (internal (newLeg (f := f₀) g₁ j)).hom)
private abbrev b₂ (J : Type) := WidePullback.base (fs₂ (J := J))
private abbrev fs₃ (j : J) := map (internal (newLeg (f := f₀) (g₂ ≫ g₁) j)).hom
private abbrev oldFst (J : Type) := pullback.fst (b₀ J) (map (internal g₂ ≫ internal g₁).hom)
private abbrev newSnd (J : Type) := pullback.snd (b₀ J) (map (internal g₂ ≫ internal g₁).hom)

private theorem sourceValue (j : J) :
    (input values sq agree ≫ WidePullback.π fs₂ j ≫ ι ((A₂ J j).pt : Type)) () =
      stageTwoValue values agree j := by
  rw [input, WidePullback.lift_π_assoc, point, lift_ι]
  rfl

private theorem directFactor (j : J) :
    (input values sq agree ≫ directPath J ≫ oldFst J ≫ WidePullback.π fs₀ j ≫ ι (A₀ : Type)) () =
      values j := by
  let e := compare[(m₀ J).cone, (m₃ J).cone, z₃ J, lim₀ J]
  let a₃ := map ((z₃ J).factor j).hom
  have he : e.hom ≫ oldFst J ≫ WidePullback.π fs₀ j = WidePullback.π fs₃ j ≫ a₃ :=
    diskWideBaseChangeIso_hom_π _ _ _ _ _ _ _ _ j
  have he' := congrArg (· ≫ ι (A₀ : Type)) he
  simp only [Category.assoc] at he'
  have h : (wideRingBaseChangeFactorPaste (z₁ J) (z₂ J) (z₃ J) j).val.hom.hom ≫
      ((z₃ J).factor j).hom = ((z₂ J).factor j).hom ≫ ((z₁ J).factor j).hom := rfl
  simp only [directPath, Category.assoc]
  rw [he']
  unfold diskWideBaseChangePasteMap
  rw [WidePullback.lift_π_assoc]
  simp only [Category.assoc, a₃, map_ι, map_ι_assoc]
  have h' := congrArg (ι ((A₂ J j).pt : Type) ≫ ·) h
  rw [h']
  exact congrArg (fun x : (A₂ J j).pt ↦ x.val.1.val.1) (sourceValue values sq agree j)

private theorem iteratedFactor (j : J) :
    (input values sq agree ≫ iteratedPath J ≫ oldFst J ≫ WidePullback.π fs₀ j ≫ ι (A₀ : Type)) () =
      values j := by
  let e₁ := compare[(m₀ J).cone, (m₁ J).cone, z₁ J, lim₀ J]
  let e₂ := compare[(m₁ J).cone, (m₂ J).cone, z₂ J, lim₁ J]
  let arrows₁ := fun j : J ↦ map (internal (newLeg (f := f₀) g₁ j)).hom
  have h₁ : e₁.hom ≫ pullback.fst (b₀ J) (map (internal g₁).hom) ≫ WidePullback.π fs₀ j =
      WidePullback.π arrows₁ j ≫ map ((z₁ J).factor j).hom :=
    diskWideBaseChangeIso_hom_π _ _ _ _ _ _ _ _ j
  have h₂ : e₂.hom ≫ pullback.fst (b₁ J) (map (internal g₂).hom) ≫ WidePullback.π arrows₁ j =
      WidePullback.π fs₂ j ≫ map ((z₂ J).factor j).hom :=
    diskWideBaseChangeIso_hom_π _ _ _ _ _ _ _ _ j
  have h₁' := congrArg (· ≫ ι (A₀ : Type)) h₁
  have h₂' := congrArg (· ≫ map ((z₁ J).factor j).hom ≫ ι (A₀ : Type)) h₂
  simp only [Category.assoc] at h₁' h₂'
  simp only [iteratedPath, oldFst, diskWideIteratedBaseChangeHom, nativeDiskPaste, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst_assoc,
    pullbackLeftPullbackSndIso_hom_fst_assoc, Category.comp_id]
  rw [h₁', h₂', map_ι, map_ι_assoc]
  exact congrArg (fun x : (A₂ J j).pt ↦ x.val.1.val.1) (sourceValue values sq agree j)

private theorem directBase :
    (input values sq agree ≫ directPath J ≫ newSnd J ≫ ι (B₂ : Type)) () = 30 := by
  let e := compare[(m₀ J).cone, (m₃ J).cone, z₃ J, lim₀ J]
  have he : e.hom ≫ newSnd J = WidePullback.base (fs₃ (J := J)) :=
    diskWideBaseChangeIso_hom_snd _ _ _ _ _ _ _ _
  have he' := congrArg (· ≫ ι (B₂ : Type)) he
  simp only [Category.assoc] at he'
  simp only [directPath, Category.assoc]
  rw [he']
  unfold diskWideBaseChangePasteMap
  rw [WidePullback.lift_base_assoc, input, WidePullback.lift_base_assoc, finalPoint, point, lift_ι]
  rfl

private theorem iteratedBase :
    (input values sq agree ≫ iteratedPath J ≫ newSnd J ≫ ι (B₂ : Type)) () = 30 := by
  let e₂ := compare[(m₁ J).cone, (m₂ J).cone, z₂ J, lim₁ J]
  have he : e₂.hom ≫ pullback.snd (b₁ J) (map (internal g₂).hom) = b₂ J :=
    diskWideBaseChangeIso_hom_snd _ _ _ _ _ _ _ _
  have he' := congrArg (· ≫ ι (B₂ : Type)) he
  simp only [Category.assoc] at he'
  simp only [iteratedPath, newSnd, diskWideIteratedBaseChangeHom, nativeDiskPaste, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_snd_assoc,
    pullbackLeftPullbackSndIso_hom_snd_assoc,
    Category.id_comp]
  rw [he', b₂, input, WidePullback.lift_base_assoc, finalPoint, point, lift_ι]
  rfl

end Readbacks

private def unequal (j : Bool) : A₀ := if j then 30 else 6
private theorem unequalSq (j : Bool) : unequal j * unequal j = 0 := by cases j <;> decide
private theorem unequalBase (j : Bool) : f₀ j (unequal j) = g₁ 6 := by cases j <;> decide

example : (input unequal unequalSq unequalBase ≫ directPath Bool ≫ oldFst Bool ≫
    WidePullback.π fs₀ false ≫ ι (A₀ : Type)) () = 6 ∧
    (input unequal unequalSq unequalBase ≫ directPath Bool ≫ oldFst Bool ≫
      WidePullback.π fs₀ true ≫ ι (A₀ : Type)) () = 30 :=
  ⟨directFactor unequal unequalSq unequalBase false,
    directFactor unequal unequalSq unequalBase true⟩

example : (input unequal unequalSq unequalBase ≫ iteratedPath Bool ≫ oldFst Bool ≫
    WidePullback.π fs₀ false ≫ ι (A₀ : Type)) () = 6 ∧
    (input unequal unequalSq unequalBase ≫ iteratedPath Bool ≫ oldFst Bool ≫
      WidePullback.π fs₀ true ≫ ι (A₀ : Type)) () = 30 :=
  ⟨iteratedFactor unequal unequalSq unequalBase false,
    iteratedFactor unequal unequalSq unequalBase true⟩

example : (input (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) ≫
    directPath (Fin 0) ≫ newSnd (Fin 0) ≫ ι (B₂ : Type)) () = 30 :=
  directBase _ _ _

example : (input (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) ≫
    iteratedPath (Fin 0) ≫ newSnd (Fin 0) ≫ ι (B₂ : Type)) () = 30 :=
  iteratedBase _ _ _

private theorem oldBase {J : Type}
    {x : Unit ⟶ pullback (b₀ J) (map (internal g₂ ≫ internal g₁).hom)}
    (newCoordinate : (x ≫ newSnd J ≫ ι (B₂ : Type)) () = 30) :
    (x ≫ oldFst J ≫ b₀ J ≫ ι (B₀ : Type)) () = 2 := by
  rw [pullback.condition_assoc, map_ι]
  exact congrArg (fun t : ZMod 60 ↦ g₁ (g₂ t)) newCoordinate

example : (input (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) ≫
    directPath (Fin 0) ≫ oldFst (Fin 0) ≫ b₀ (Fin 0) ≫ ι (B₀ : Type)) () = 2 := by
  rw [← Category.assoc (input _ _ _)]
  exact oldBase (directBase _ _ _)

example : (input (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) ≫
    iteratedPath (Fin 0) ≫ oldFst (Fin 0) ≫ b₀ (Fin 0) ≫ ι (B₀ : Type)) () = 2 := by
  rw [← Category.assoc (input _ _ _)]
  exact oldBase (iteratedBase _ _ _)

example : directPath Bool = iteratedPath Bool :=
  diskWideBaseChange_paste (z₁ Bool) (z₂ Bool) (z₃ Bool) (lim₀ Bool) (lim₁ Bool)

end SquareZeroWidePullbackIteratedBaseChangeTest
