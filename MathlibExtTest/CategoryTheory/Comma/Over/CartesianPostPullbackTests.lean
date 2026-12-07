/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comma.Over.CartesianPostPullback
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! Tagging points by `true` is Cartesian even though it is not invertible. -/

noncomputable section

open CategoryTheory Limits Opposite

namespace CartesianPostPullbackTest

private abbrev F := 𝟭 (Type : Type 1)
private abbrev G : Type ⥤ Type := Types.binaryProductFunctor.obj Bool

private instance : PreservesLimitsOfShape WalkingCospan G := by
  let := prod_preservesConnectedLimits (J := WalkingCospan) Bool
  exact preservesLimitsOfShape_of_natIso (Types.binaryProductIsoProd.app Bool).symm

private def tag : F ⟶ G where
  app X := ↾fun x : X ↦ (true, x)
  naturality _ _ _ := rfl

example : ¬ Function.Surjective (tag.app Bool) := by
  intro surj
  obtain ⟨_, eq⟩ := surj (false, true)
  have tagEq := congrArg (fun value : Bool × Bool ↦ value.1) eq
  change true = false at tagEq
  cases tagEq

private theorem tag_cartesian : tag.Equifibered := by
  intro X Y arrow
  refine IsPullback.mk' (tag.naturality arrow) ?_ ?_
  · intro T first second _ equalTag
    apply ConcreteCategory.hom_ext
    intro t
    exact congrArg Prod.snd (ConcreteCategory.congr_hom equalTag t)
  · intro T top bot square
    refine ⟨↾fun t ↦ (bot t).2, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro t
      exact (congrArg Prod.snd (ConcreteCategory.congr_hom square t)).symm
    · apply ConcreteCategory.hom_ext
      intro t
      apply Prod.ext
      · have ht := congrArg (fun value : Bool × Y ↦ value.1)
          (ConcreteCategory.congr_hom square t)
        exact ht
      · rfl

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private def q : Fin 4 ⟶ Bool := ↾fun i ↦ i == 3
private abbrev A := Over.mk q
private abbrev σ := (Over.cartesianPostPullback tag tag_cartesian).1

private def cell (K : Type ⥤ Type) [PreservesLimitsOfShape WalkingCospan K] :
    (Over.post K).obj ((Over.pullback f).obj A) ⟶
      (Over.pullback (K.map f)).obj ((Over.post K).obj A) :=
  ((Over.postPullbackStrongTrans K).naturality f.op.toLoc).hom.toNatTrans.app A

private theorem cell_fst (K : Type ⥤ Type) [PreservesLimitsOfShape WalkingCospan K] :
    (cell K).left ≫ pullback.fst (K.map q) (K.map f) = K.map (pullback.fst q f) := by
  let := preservesPullbacksOverOfPreservesPullbacks K Bool
  exact overPostPullbackIso_hom_app_left_fst K f A

private theorem sigma_fst {X : Type} (E : Over X) :
    ((σ X).hom.app E).left ≫ pullback.fst (G.map E.hom) (tag.app X) = tag.app E.left :=
  (tag_cartesian E.hom).flip.isoPullback_hom_fst

private theorem flatten_fst {X Y Z : Type} (a : X ⟶ Y) (b : Y ⟶ Z) (E : Over Z) :
    ((Over.pullbackComp a b).inv.app E).left ≫ pullback.fst E.hom (a ≫ b) =
      pullback.fst ((Over.pullback b).obj E).hom a ≫ pullback.fst E.hom b := by
  rw [← Over.pullbackComp_hom_app_fst_fst a b E, ← Category.assoc, ← Over.comp_left,
    Iso.inv_hom_id_app, Over.id_left, Category.id_comp]
  rfl

private abbrev src := (Over.post F).obj ((Over.pullback f).obj A)
private abbrev A' := (Over.post G).obj A
private abbrev out := (Over.pullback (tag.app (Fin 3) ≫ G.map f)).obj A'

private def upper : src ⟶ out :=
  cell F ≫ (Over.pullback (F.map f)).map ((σ Bool).hom.app A) ≫
    (Over.pullbackComp (F.map f) (tag.app Bool)).inv.app A' ≫
    (Over.pullbackOfHomEqIso (tag.naturality f)).hom.app A'

private def lower : src ⟶ out :=
  (σ (Fin 3)).hom.app ((Over.pullback f).obj A) ≫ (Over.pullback (tag.app (Fin 3))).map (cell G) ≫
    (Over.pullbackComp (tag.app (Fin 3)) (G.map f)).inv.app A'

private def payload : out.left ⟶ G.obj A.left :=
  pullback.fst A'.hom (tag.app (Fin 3) ≫ G.map f)

private theorem upper_payload : upper.left ≫ payload = F.map (pullback.fst q f) ≫ tag.app _ := by
  simp only [upper, payload, Over.comp_left, Category.assoc]
  erw [Over.pullbackOfHomEqIso_hom_fst, flatten_fst,
    DependentBeckChevalley.overPullbackMap_fst_assoc, sigma_fst, reassoc_of% (cell_fst F)]
  rfl

private theorem lower_payload : lower.left ≫ payload = tag.app _ ≫ G.map (pullback.fst q f) := by
  simp only [lower, payload, Over.comp_left, Category.assoc]
  erw [flatten_fst, DependentBeckChevalley.overPullbackMap_fst_assoc,
    cell_fst, reassoc_of% (sigma_fst ((Over.pullback f).obj A))]
  rfl

private def point : PUnit ⟶ pullback q f :=
  pullback.lift (↾fun _ : PUnit ↦ (2 : Fin 4)) (↾fun _ : PUnit ↦ (0 : Fin 3)) (by rfl)

-- The two paths are evaluated separately, before using their coherence equation.
example : (point ≫ upper.left ≫ payload) PUnit.unit = (true, (2 : Fin 4)) ∧
    (point ≫ lower.left ≫ payload) PUnit.unit = (true, (2 : Fin 4)) ∧
    (point ≫ upper.left ≫ out.hom) PUnit.unit = (0 : Fin 3) ∧
    (point ≫ lower.left ≫ out.hom) PUnit.unit = (0 : Fin 3) := by
  have hp : point ≫ pullback.fst q f = (↾fun _ : PUnit ↦ (2 : Fin 4)) :=
    pullback.lift_fst _ _ _
  have hb : point ≫ pullback.snd q f = (↾fun _ : PUnit ↦ (0 : Fin 3)) :=
    pullback.lift_snd _ _ _
  have base : src.hom = pullback.snd q f := rfl
  rw [upper_payload, lower_payload, Over.w upper, Over.w lower, base, hb]
  constructor
  · change (point ≫ pullback.fst q f ≫ tag.app _) PUnit.unit = _
    rw [← Category.assoc, hp]
    rfl
  · refine ⟨?_, rfl, rfl⟩
    change (true, (point ≫ pullback.fst q f) PUnit.unit) = _
    rw [hp]
    rfl

end CartesianPostPullbackTest
