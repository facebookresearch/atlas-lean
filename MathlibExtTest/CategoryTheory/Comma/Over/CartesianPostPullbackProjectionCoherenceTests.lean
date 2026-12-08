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

/-! The cross-base slice comparison for `Bool × - ⟶ Id` retains the payload and
base tag along both routes. At the intermediate base, the tag and the restricted
base value can be read before flattening. -/

noncomputable section

open CategoryTheory Limits Opposite

namespace CartesianPostPullbackProjectionCoherenceTest

private abbrev F : Type ⥤ Type := Types.binaryProductFunctor.obj Bool
private abbrev G := 𝟭 (Type : Type 1)

private instance : PreservesLimitsOfShape WalkingCospan F := by
  let := prod_preservesConnectedLimits (J := WalkingCospan) Bool
  exact preservesLimitsOfShape_of_natIso (Types.binaryProductIsoProd.app Bool).symm

private def project : F ⟶ G where
  app X := ↾fun x : Bool × X ↦ x.2
  naturality _ _ _ := rfl

private theorem project_cartesian : project.Equifibered := by
  intro X Y arrow
  refine IsPullback.mk' (project.naturality arrow) ?_ ?_
  · intro T a b sameTop sameBottom
    apply ConcreteCategory.hom_ext
    intro t
    have ht := ConcreteCategory.congr_hom sameTop t
    have hb := ConcreteCategory.congr_hom sameBottom t
    change ((a t).1, arrow (a t).2) = ((b t).1, arrow (b t).2) at ht
    change (a t).2 = (b t).2 at hb
    have tags : (a t).1 = (b t).1 := congrArg (fun x : Bool × Y ↦ x.1) ht
    exact Prod.ext tags hb
  · intro T top bottom square
    refine ⟨↾fun t ↦ ((top t).1, bottom t), ?_, rfl⟩
    apply ConcreteCategory.hom_ext
    intro t
    have h := ConcreteCategory.congr_hom square t
    change (top t).2 = arrow (bottom t) at h
    change ((top t).1, arrow (bottom t)) = top t
    exact Prod.ext rfl h.symm

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 2
private def q : Fin 4 ⟶ Bool := ↾fun j ↦ j == 3
private abbrev A := Over.mk q
private abbrev B := (Over.post G).obj A
private abbrev E := (Over.pullback f).obj A
private abbrev source := (Over.post F).obj E
private abbrev target := (Over.pullback (project.app (Fin 3) ≫ G.map f)).obj B
private abbrev σ := (Over.cartesianPostPullback project project_cartesian).1

private def cell (K : Type ⥤ Type) [PreservesLimitsOfShape WalkingCospan K] :
    (Over.post K).obj E ⟶ (Over.pullback (K.map f)).obj ((Over.post K).obj A) :=
  ((Over.postPullbackStrongTrans K).naturality f.op.toLoc).hom.toNatTrans.app A

private abbrev topSlice := (Over.pullback (project.app Bool)).obj B
private abbrev lowerSlice := (Over.pullback (G.map f)).obj B
private abbrev topFst := pullback.fst topSlice.hom (F.map f)
private abbrev lowerFst := pullback.fst lowerSlice.hom (project.app (Fin 3))

private def upperPrefix : source ⟶ (Over.pullback (F.map f)).obj topSlice :=
  cell F ≫ (Over.pullback (F.map f)).map ((σ Bool).hom.app A)

private def lowerPrefix : source ⟶ (Over.pullback (project.app (Fin 3))).obj lowerSlice :=
  (σ (Fin 3)).hom.app E ≫ (Over.pullback (project.app (Fin 3))).map (cell G)

private def upper : source ⟶ target :=
  upperPrefix ≫ (Over.pullbackComp (F.map f) (project.app Bool)).inv.app B ≫
    (Over.pullbackOfHomEqIso (project.naturality f)).hom.app B

private def lower : source ⟶ target :=
  lowerPrefix ≫ (Over.pullbackComp (project.app (Fin 3)) (G.map f)).inv.app B

private abbrev payload : target.left ⟶ Fin 4 :=
  pullback.fst B.hom (project.app (Fin 3) ≫ G.map f)

private theorem cell_fst (K : Type ⥤ Type) [PreservesLimitsOfShape WalkingCospan K] :
    (cell K).left ≫ pullback.fst (K.map q) (K.map f) = K.map (pullback.fst q f) := by
  let := preservesPullbacksOverOfPreservesPullbacks K Bool
  exact overPostPullbackIso_hom_app_left_fst K f A

private theorem sigma_fst {X : Type} (D : Over X) :
    ((σ X).hom.app D).left ≫ pullback.fst (G.map D.hom) (project.app X) = project.app D.left :=
  (project_cartesian D.hom).flip.isoPullback_hom_fst

private theorem flatten_fst {X Y Z : Type} (a : X ⟶ Y) (b : Y ⟶ Z) (D : Over Z) :
    ((Over.pullbackComp a b).inv.app D).left ≫ pullback.fst D.hom (a ≫ b) =
      pullback.fst ((Over.pullback b).obj D).hom a ≫ pullback.fst D.hom b := by
  rw [← Over.pullbackComp_hom_app_fst_fst a b D, ← Category.assoc, ← Over.comp_left,
    Iso.inv_hom_id_app, Over.id_left, Category.id_comp]
  rfl

private theorem upper_prefix_payload : upperPrefix.left ≫ topFst ≫
    pullback.fst B.hom (project.app Bool) = F.map (pullback.fst q f) ≫ project.app (Fin 4) := by
  have restrict : ((Over.pullback (F.map f)).map ((σ Bool).hom.app A)).left ≫ topFst =
      pullback.fst (F.map q) (F.map f) ≫ ((σ Bool).hom.app A).left :=
    DependentBeckChevalley.overPullbackMap_fst (f := F.map f) ((σ Bool).hom.app A)
  simp only [upperPrefix, Over.comp_left, Category.assoc, reassoc_of% restrict,
    reassoc_of% (cell_fst F)]
  exact congrArg (F.map (pullback.fst q f) ≫ ·) (sigma_fst A)

private theorem lower_prefix_payload : lowerPrefix.left ≫ lowerFst ≫
    pullback.fst B.hom (G.map f) = project.app E.left ≫ G.map (pullback.fst q f) := by
  have restrict : ((Over.pullback (project.app (Fin 3))).map (cell G)).left ≫ lowerFst =
      pullback.fst (G.map E.hom) (project.app (Fin 3)) ≫ (cell G).left :=
    DependentBeckChevalley.overPullbackMap_fst (f := project.app (Fin 3)) (cell G)
  simp only [lowerPrefix, Over.comp_left, Category.assoc, reassoc_of% restrict,
    reassoc_of% (sigma_fst E)]
  exact congrArg (project.app E.left ≫ ·) (cell_fst G)

private theorem upper_payload : upper.left ≫ payload =
    F.map (pullback.fst q f) ≫ project.app (Fin 4) := by
  have transport : ((Over.pullbackOfHomEqIso (project.naturality f)).hom.app B).left ≫ payload =
      pullback.fst B.hom (F.map f ≫ project.app Bool) :=
    Over.pullbackOfHomEqIso_hom_fst (project.naturality f) B
  simp only [upper, Over.comp_left, Category.assoc, transport,
    flatten_fst (F.map f) (project.app Bool) B]
  exact upper_prefix_payload

private theorem lower_payload : lower.left ≫ payload =
    project.app E.left ≫ G.map (pullback.fst q f) := by
  simp only [lower, Over.comp_left, Category.assoc,
    flatten_fst (project.app (Fin 3)) (G.map f) B]
  exact lower_prefix_payload

private theorem upper_middle : upperPrefix.left ≫ topFst ≫ topSlice.hom =
    source.hom ≫ F.map f := by
  have proj : topFst ≫ topSlice.hom =
      ((Over.pullback (F.map f)).obj topSlice).hom ≫ F.map f := pullback.condition
  rw [proj, ← Category.assoc, Over.w upperPrefix]

private theorem lower_middle : lowerPrefix.left ≫ lowerFst ≫ lowerSlice.hom ≫ G.map f =
    source.hom ≫ project.app (Fin 3) ≫ G.map f := by
  have proj : lowerFst ≫ lowerSlice.hom =
      ((Over.pullback (project.app (Fin 3))).obj lowerSlice).hom ≫ project.app (Fin 3) :=
    pullback.condition
  rw [← Category.assoc lowerFst, proj]
  exact (reassoc_of% (Over.w lowerPrefix)) (project.app (Fin 3) ≫ G.map f)

private def value {X : Type} (x : X) : PUnit ⟶ X := ↾fun _ ↦ x

private def point (tag : Bool) (j : Fin 4) (i : Fin 3) (h : q j = f i) :
    PUnit ⟶ source.left :=
  let p := pullback.lift (value j) (value i) (ConcreteCategory.hom_ext _ _ fun _ ↦ h)
  ↾fun t ↦ (tag, p t)

private theorem point_payload (tag : Bool) (j : Fin 4) (i : Fin 3) (h : q j = f i) :
    (F.map (pullback.fst q f) (point tag j i h PUnit.unit)).2 = j := by
  have w : value j ≫ q = value i ≫ f := ConcreteCategory.hom_ext _ _ fun _ ↦ h
  exact ConcreteCategory.congr_hom (pullback.lift_fst (value j) (value i) w) PUnit.unit

private theorem point_base (tag : Bool) (j : Fin 4) (i : Fin 3) (h : q j = f i) :
    source.hom (point tag j i h PUnit.unit) = (tag, i) := by
  exact congrArg (fun x : Fin 3 ↦ (tag, x))
    (ConcreteCategory.congr_hom (pullback.lift_snd (value j) (value i)
      (ConcreteCategory.hom_ext _ _ fun _ ↦ h)) PUnit.unit)

private theorem readUpper (tag : Bool) (j : Fin 4) (i : Fin 3) (h : q j = f i) :
    let x := point tag j i h PUnit.unit
    payload (upper.left x) = j ∧ target.hom (upper.left x) = (tag, i) ∧
      topSlice.hom (topFst (upperPrefix.left x)) = (tag, f i) := by
  dsimp only
  let x := point tag j i h PUnit.unit
  have hp := ConcreteCategory.congr_hom upper_payload x
  have hb := ConcreteCategory.congr_hom (Over.w upper) x
  have hm := ConcreteCategory.congr_hom upper_middle x
  change payload (upper.left x) = _ at hp
  change target.hom (upper.left x) = source.hom x at hb
  change topSlice.hom (topFst (upperPrefix.left x)) = F.map f (source.hom x) at hm
  exact ⟨hp.trans (point_payload tag j i h), hb.trans (point_base tag j i h),
    hm.trans (congrArg (fun z : Bool × Fin 3 ↦ (z.1, f z.2)) (point_base tag j i h))⟩

private theorem readLower (tag : Bool) (j : Fin 4) (i : Fin 3) (h : q j = f i) :
    let x := point tag j i h PUnit.unit
    payload (lower.left x) = j ∧ target.hom (lower.left x) = (tag, i) ∧
      G.map f (lowerSlice.hom (lowerFst (lowerPrefix.left x))) = f i := by
  dsimp only
  let x := point tag j i h PUnit.unit
  have hp := ConcreteCategory.congr_hom lower_payload x
  have hb := ConcreteCategory.congr_hom (Over.w lower) x
  have hm := ConcreteCategory.congr_hom lower_middle x
  change payload (lower.left x) = _ at hp
  change target.hom (lower.left x) = source.hom x at hb
  change G.map f (lowerSlice.hom (lowerFst (lowerPrefix.left x))) = f (source.hom x).2 at hm
  exact ⟨hp.trans (point_payload tag j i h), hb.trans (point_base tag j i h),
    hm.trans (congrArg (fun z : Bool × Fin 3 ↦ f z.2) (point_base tag j i h))⟩

-- Distinct payloads in one fibre, with both tags, and a point in the other fibre.
example : f 0 = f 1 ∧ f 1 ≠ f 2 := by decide

example :
    let x := point true 2 1 rfl PUnit.unit
    payload (upper.left x) = 2 ∧ target.hom (upper.left x) = (true, 1) ∧
      topSlice.hom (topFst (upperPrefix.left x)) = (true, false) := readUpper true 2 1 rfl

example :
    let x := point false 1 1 rfl PUnit.unit
    payload (lower.left x) = 1 ∧ target.hom (lower.left x) = (false, 1) ∧
      G.map f (lowerSlice.hom (lowerFst (lowerPrefix.left x))) = false := readLower false 1 1 rfl

example :
    let x := point false 3 2 rfl PUnit.unit
    payload (upper.left x) = 3 ∧ target.hom (upper.left x) = (false, 2) ∧
      topSlice.hom (topFst (upperPrefix.left x)) = (false, true) := readUpper false 3 2 rfl

example :
    let x := point true 3 2 rfl PUnit.unit
    payload (lower.left x) = 3 ∧ target.hom (lower.left x) = (true, 2) ∧
      G.map f (lowerSlice.hom (lowerFst (lowerPrefix.left x))) = true := readLower true 3 2 rfl

-- Vary one input at a time: payload in a fixed fibre, tag at a fixed point, and
-- base label without changing its image in Bool.
example :
    let x := point true 1 1 rfl PUnit.unit
    payload (upper.left x) = 1 ∧ target.hom (upper.left x) = (true, 1) ∧
      topSlice.hom (topFst (upperPrefix.left x)) = (true, false) := readUpper true 1 1 rfl

example :
    let x := point false 2 1 rfl PUnit.unit
    payload (lower.left x) = 2 ∧ target.hom (lower.left x) = (false, 1) ∧
      G.map f (lowerSlice.hom (lowerFst (lowerPrefix.left x))) = false := readLower false 2 1 rfl

example :
    let x := point false 2 1 rfl PUnit.unit
    target.hom (upper.left x) = (false, 1) ∧
      topSlice.hom (topFst (upperPrefix.left x)) = (false, false) :=
  (readUpper false 2 1 rfl).2

example : target.hom (lower.left (point true 1 1 rfl PUnit.unit)) = (true, 1) :=
  (readLower true 1 1 rfl).2.1

example : target.hom (upper.left (point true 2 0 rfl PUnit.unit)) = (true, 0) :=
  (readUpper true 2 0 rfl).2.1

example : target.hom (lower.left (point false 1 0 rfl PUnit.unit)) = (false, 0) :=
  (readLower false 1 0 rfl).2.1

end CartesianPostPullbackProjectionCoherenceTest
