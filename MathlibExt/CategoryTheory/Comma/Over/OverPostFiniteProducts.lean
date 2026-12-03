/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
-- Ported to ATLAS; imports and projection proofs adapted for Lean/Mathlib 4.36.
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Comma/Over/OverPostFiniteProducts.lean`
(Apache License 2.0).
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

@[expose] public section

/-!
# Finite products for postcomposition between slices

For a fixed base `X`, binary products in `Over X` are pullbacks over `X`.  Consequently the
postcomposition functor induced by `F` only needs to preserve cospans whose common target is `X`,
not every pullback in the source category.  This file packages that smaller hypothesis and derives
finite-product preservation in the slice.

It also records the complementary comparison saying that a finite-product-preserving functor sends
the constant object `X ⨉ Y ⟶ X` to the corresponding constant object over `F.obj X`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (F : C ⥤ D) (X : C)

attribute [local instance] Over.cartesianMonoidalCategory

/-- `F` preserves all pullbacks of pairs of arrows into the fixed object `X`.  This is the exact
base-relative condition controlling binary products of `Over.post F : Over X ⥤ Over (F.obj X)`. -/
class PreservesPullbacksOver : Prop where
  preserves (A B : Over X) : PreservesLimit (cospan A.hom B.hom) F

/-- For `f : X ⟶ Y` and a functor preserving pullbacks over `Y`, the natural comparison is
`Over.pullback f ⋙ Over.post F ≅ Over.post F ⋙ Over.pullback (F.map f)` from `Over Y` to
`Over (F.obj X)`. It uses limit-chosen pullbacks along `f` and `F.map f`, with forward
component `pullbackComparison F E.hom f` on underlying objects at `E : Over Y`. -/
noncomputable def overPostPullbackIso {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] [HasPullbacksAlong (F.map f)]
    [PreservesPullbacksOver F Y] :
    Over.pullback f ⋙ Over.post F ≅ Over.post F ⋙ Over.pullback (F.map f) :=
  NatIso.ofComponents
    (fun E => by
      let : PreservesLimit (cospan E.hom f) F :=
        PreservesPullbacksOver.preserves (F := F) (X := Y) E (Over.mk f)
      exact Over.isoMk (PreservesPullback.iso F E.hom f)
        (PreservesPullback.iso_hom_snd F E.hom f))
    (by
      intro E E' k
      let : PreservesLimit (cospan E.hom f) F :=
        PreservesPullbacksOver.preserves (F := F) (X := Y) E (Over.mk f)
      let : PreservesLimit (cospan E'.hom f) F :=
        PreservesPullbacksOver.preserves (F := F) (X := Y) E' (Over.mk f)
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp only [Over.comp_left, Functor.comp_map, Over.pullback_map_left,
          Over.isoMk_hom_left]
        dsimp [Over.post]
        simp only [Over.homMk_left, Category.assoc, pullbackComparison_comp_fst,
          pullbackComparison_comp_fst_assoc, Over.pullback_map_left, pullback.lift_fst,
          ← F.map_comp]
      · simp only [Over.comp_left, Functor.comp_map, Over.pullback_map_left,
          Over.isoMk_hom_left]
        dsimp [Over.post]
        simp only [Over.homMk_left, Category.assoc, pullbackComparison_comp_snd,
          Over.pullback_map_left, pullback.lift_snd, ← F.map_comp])

/-- For `E : Over Y`, assuming pullback preservation over `Y` and pullbacks along `f` and
`F.map f`, the underlying forward component satisfies
`((overPostPullbackIso F f).hom.app E).left = pullbackComparison F E.hom f`.
Both sides use the same limit-chosen source and target pullback objects. -/
@[simp]
theorem overPostPullbackIso_hom_app_left {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] [HasPullbacksAlong (F.map f)]
    [PreservesPullbacksOver F Y] (E : Over Y) :
    ((overPostPullbackIso F f).hom.app E).left =
      pullbackComparison F E.hom f := by
  let : PreservesLimit (cospan E.hom f) F :=
    PreservesPullbacksOver.preserves (F := F) (X := Y) E (Over.mk f)
  rfl

/-- For `E : Over Y`, the limit-chosen pullback/postcomposition comparison satisfies
`((overPostPullbackIso F f).hom.app E).left ≫ pullback.fst (F.map E.hom) (F.map f) =
F.map (pullback.fst E.hom f)`, assuming preservation of pullbacks over `Y`. -/
@[reassoc (attr := simp)]
theorem overPostPullbackIso_hom_app_left_fst {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] [HasPullbacksAlong (F.map f)]
    [PreservesPullbacksOver F Y] (E : Over Y) :
    ((overPostPullbackIso F f).hom.app E).left ≫
        pullback.fst (F.map E.hom) (F.map f) =
      F.map (pullback.fst E.hom f) := by
  let : PreservesLimit (cospan E.hom f) F :=
    PreservesPullbacksOver.preserves (F := F) (X := Y) E (Over.mk f)
  rw [overPostPullbackIso_hom_app_left]
  exact PreservesPullback.iso_hom_fst F E.hom f

section SliceProducts

variable [HasPullbacks C] [HasPullbacks D]

lemma overPost_prodComparison_left (A B : Over X) :
    (CartesianMonoidalCategory.prodComparison
      (Over.post F (X := X)) A B).left =
      pullbackComparison F A.hom B.hom := by
  rfl

noncomputable local instance overPost_prodComparison_isIso
    [PreservesPullbacksOver F X] (A B : Over X) :
    IsIso (CartesianMonoidalCategory.prodComparison
      (Over.post F (X := X)) A B) := by
  let : PreservesLimit (cospan A.hom B.hom) F :=
    PreservesPullbacksOver.preserves (F := F) (X := X) A B
  let q := CartesianMonoidalCategory.prodComparison
    (Over.post F (X := X)) A B
  have : IsIso q.left := by
    rw [overPost_prodComparison_left]
    rw [← PreservesPullback.iso_hom]
    infer_instance
  have : IsIso ((Over.forget (F.obj X)).map q) := by
    change IsIso q.left
    infer_instance
  exact isIso_of_reflects_iso q (Over.forget (F.obj X))

lemma overPost_terminalComparison_left :
    (CartesianMonoidalCategory.terminalComparison
      (Over.post F (X := X))).left = F.map (𝟙 X) :=
  rfl

noncomputable local instance overPost_terminalComparison_isIso :
    IsIso (CartesianMonoidalCategory.terminalComparison
      (Over.post F (X := X))) := by
  let q := CartesianMonoidalCategory.terminalComparison
    (Over.post F (X := X))
  have : IsIso q.left := by
    rw [overPost_terminalComparison_left]
    rw [F.map_id]
    exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
  have : IsIso ((Over.forget (F.obj X)).map q) := by
    change IsIso q.left
    infer_instance
  exact isIso_of_reflects_iso q (Over.forget (F.obj X))

/-- Preservation of pullbacks over one base is enough for postcomposition to preserve all finite
products in that slice. -/
theorem preservesFiniteProductsOverPost [PreservesPullbacksOver F X] :
    PreservesFiniteProducts (Over.post F (X := X)) := by
  let : PreservesLimitsOfShape (Discrete WalkingPair)
      (Over.post F (X := X)) :=
    preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison _
  let : PreservesLimit (Functor.empty.{0} (Over X))
      (Over.post F (X := X)) :=
    CartesianMonoidalCategory.preservesLimit_empty_of_isIso_terminalComparison
      (Over.post F (X := X))
  let : PreservesLimitsOfShape (Discrete PEmpty.{1})
      (Over.post F (X := X)) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal
    (Over.post F (X := X))

omit [HasPullbacks C] [HasPullbacks D] in
/-- Ordinary pullback preservation implies fixed-base pullback preservation.  Keeping this as an
explicit constructor avoids installing an overly eager global instance. -/
theorem preservesPullbacksOverOfPreservesPullbacks
    [PreservesLimitsOfShape WalkingCospan F] : PreservesPullbacksOver F X :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Conversely, finite-product preservation by postcomposition on the slice recovers preservation
of every pullback whose common target is the chosen base. -/
theorem preservesPullbacksOverOfPreservesFiniteProducts
    [PreservesFiniteProducts (Over.post F (X := X))] : PreservesPullbacksOver F X where
  preserves A B := by
    let q := CartesianMonoidalCategory.prodComparison
      (Over.post F (X := X)) A B
    have : IsIso q := by
      infer_instance
    have hleft : IsIso q.left := by
      change IsIso ((Over.forget (F.obj X)).map q)
      infer_instance
    have : IsIso (pullbackComparison F A.hom B.hom) := by
      rw [← overPost_prodComparison_left]
      exact hleft
    exact PreservesPullback.of_iso_comparison F

end SliceProducts

section ConstantObjects

variable {C₀ : Type u₁} [Category.{v₁} C₀] [HasFiniteProducts C₀]
variable {D₀ : Type u₂} [Category.{v₂} D₀] [HasFiniteProducts D₀]

/-- For a finite-product-preserving `G` and base `X`, the natural isomorphism
`Over.star X ⋙ Over.post G ≅ G ⋙ Over.star (G.obj X)` compares constant objects over the
image base. Its component at `Y` has underlying forward map `prodComparison G X Y`, using
the limit-chosen products in the two categories. -/
noncomputable def overPostStarIso (G : C₀ ⥤ D₀) [PreservesFiniteProducts G] (X : C₀) :
    Over.star X ⋙ Over.post G ≅ G ⋙ Over.star (G.obj X) :=
  NatIso.ofComponents
    (fun Y ↦ by
      let : PreservesLimit (pair X Y) G := inferInstance
      exact Over.isoMk (PreservesLimitPair.iso G X Y)
        (by
          convert Limits.prodComparison_fst G X Y using 1
          all_goals simp only [Functor.comp_obj, Over.post_obj, Over.mk_left,
            Over.mk_hom, Over.star_obj_left, Over.star_obj_hom, PreservesLimitPair.iso_hom]
          all_goals rfl))
    (by
      intro Y Z f
      apply Over.OverMorphism.ext
      change G.map (prod.map (𝟙 X) f) ≫ prodComparison G X Z =
        prodComparison G X Y ≫ prod.map (𝟙 (G.obj X)) (G.map f)
      simpa only [G.map_id] using prodComparison_natural (F := G) (𝟙 X) f)

@[simp]
theorem overPostStarIso_hom_app_left (G : C₀ ⥤ D₀) [PreservesFiniteProducts G]
    (X Y : C₀) :
    ((overPostStarIso G X).hom.app Y).left = prodComparison G X Y := by
  unfold overPostStarIso
  simp only [NatIso.ofComponents_hom_app]
  exact PreservesLimitPair.iso_hom G X Y

@[simp]
theorem overPostStarIso_inv_app_left (G : C₀ ⥤ D₀) [PreservesFiniteProducts G]
    (X Y : C₀) :
    ((overPostStarIso G X).inv.app Y).left = inv (prodComparison G X Y) := by
  let : PreservesLimit (pair X Y) G := inferInstance
  unfold overPostStarIso
  simp only [NatIso.ofComponents_inv_app]
  apply Iso.inv_ext
  rw [PreservesLimitPair.iso_hom]
  simp

@[reassoc (attr := simp)]
theorem overPostStarIso_hom_app_left_fst (G : C₀ ⥤ D₀) [PreservesFiniteProducts G]
    (X Y : C₀) :
    ((overPostStarIso G X).hom.app Y).left ≫ prod.fst = G.map prod.fst := by
  rw [overPostStarIso_hom_app_left]
  exact prodComparison_fst G X Y

@[reassoc (attr := simp)]
theorem overPostStarIso_hom_app_left_snd (G : C₀ ⥤ D₀) [PreservesFiniteProducts G]
    (X Y : C₀) :
    ((overPostStarIso G X).hom.app Y).left ≫ prod.snd = G.map prod.snd := by
  rw [overPostStarIso_hom_app_left]
  exact prodComparison_snd G X Y

end ConstantObjects

section ConstantObjectsPullback

variable {C₀ : Type u₁} [Category.{v₁} C₀] [HasPullbacks C₀]
variable [HasFiniteProducts C₀]
variable {D₀ : Type u₂} [Category.{v₂} D₀] [HasPullbacks D₀]
variable [HasFiniteProducts D₀]

/-- In a category with finite products and pullbacks, the canonical constant-object comparison
for `f : X ⟶ Y` satisfies
`((Over.starPullbackIsoStar f).hom.app A).left ≫ prod.snd =
pullback.fst ((Over.star Y).obj A).hom f ≫ prod.snd`.
The products, pullbacks and comparison are Mathlib's limit-chosen ones. -/
@[reassoc (attr := simp)]
theorem starPullbackIsoStar_hom_app_left_snd
    {X Y : C₀} (f : X ⟶ Y) (A : C₀) :
    ((Over.starPullbackIsoStar f).hom.app A).left ≫ prod.snd =
      pullback.fst ((Over.star Y).obj A).hom f ≫ prod.snd := by
  let q := pullback.map ((Over.star Y).obj A).hom f (prod.fst : Y ⨯ A ⟶ Y) f
    (𝟙 (Y ⨯ A)) (𝟙 X) (𝟙 Y)
    (by
      exact (Category.comp_id (((Over.star Y).obj A).hom)).trans
        ((Over.star_obj_hom Y A).trans (Category.id_comp (prod.fst : Y ⨯ A ⟶ Y)).symm))
    (by simp)
  have hq : q ≫ pullback.fst (prod.fst : Y ⨯ A ⟶ Y) f =
      pullback.fst ((Over.star Y).obj A).hom f := by
    simp only [q, pullback.map, pullback.lift_fst]
    exact Category.comp_id _
  have hp : (pullbackSymmetry (prod.fst : Y ⨯ A ⟶ Y) f).hom ≫
        (pullbackProdFstIsoProd f A).hom ≫ prod.snd =
      pullback.fst (prod.fst : Y ⨯ A ⟶ Y) f ≫ prod.snd := by
    rw [pullbackProdFstIsoProd_hom_snd, pullbackSymmetry_hom_comp_snd_assoc]
  have h := (congrArg (fun k ↦ q ≫ k) hp).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ prod.snd) hq))
  convert h using 1
  all_goals try simp only [Over.starPullbackIsoStar_hom_app_left, q]
  · rfl
  · exact (Category.assoc q
      ((pullbackSymmetry (prod.fst : Y ⨯ A ⟶ Y) f).hom ≫
        (pullbackProdFstIsoProd f A).hom) prod.snd).trans
      (congrArg (fun k ↦ q ≫ k) (Category.assoc _ _ _))
  · rfl

/-- In a category with finite products and pullbacks, the inverse canonical constant-object
comparison satisfies
`((Over.starPullbackIsoStar f).inv.app A).left ≫
pullback.fst ((Over.star Y).obj A).hom f ≫ prod.snd = prod.snd`.
The products and pullbacks are limit-chosen. -/
@[reassoc (attr := simp)]
theorem starPullbackIsoStar_inv_app_left_fst_snd
    {X Y : C₀} (f : X ⟶ Y) (A : C₀) :
    ((Over.starPullbackIsoStar f).inv.app A).left ≫
        pullback.fst ((Over.star Y).obj A).hom f ≫ prod.snd =
      prod.snd := by
  slice_lhs 2 3 => exact
    (by simpa only [Functor.id_obj] using
      (starPullbackIsoStar_hom_app_left_snd f A).symm
    )
  have h := congrArg (fun q ↦ q.left ≫ (prod.snd : X ⨯ A ⟶ A))
    (Iso.inv_hom_id_app (Over.starPullbackIsoStar f) A)
  simp only [Over.comp_left, Over.id_left] at h
  exact (Category.assoc _ _ _).symm.trans (h.trans (Category.id_comp _))

private theorem overPostPullbackIso_hom_app_star_left_fst
    (G : Functor C₀ D₀) [PreservesFiniteProducts G]
    {X Y : C₀} (f : X ⟶ Y) [PreservesPullbacksOver G Y] (A : C₀) :
    ((overPostPullbackIso G f).hom.app ((Over.star Y).obj A) ≫
        (Over.pullback (G.map f)).map
          ((overPostStarIso G Y).hom.app A) ≫
        (Over.starPullbackIsoStar (G.map f)).hom.app (G.obj A)).left ≫ prod.fst =
      ((Over.post G).map ((Over.starPullbackIsoStar f).hom.app A) ≫
        (overPostStarIso G X).hom.app A).left ≫ prod.fst := by
  have hl := Over.w
    ((overPostPullbackIso G f).hom.app ((Over.star Y).obj A) ≫
      (Over.pullback (G.map f)).map
        ((overPostStarIso G Y).hom.app A) ≫
      (Over.starPullbackIsoStar (G.map f)).hom.app (G.obj A))
  have hr := Over.w
    ((Over.post G).map ((Over.starPullbackIsoStar f).hom.app A) ≫
      (overPostStarIso G X).hom.app A)
  have hs : ((Over.star (G.obj X)).obj (G.obj A)).hom = prod.fst :=
    Over.star_obj_hom _ _
  rw [← hs]
  exact hl.trans hr.symm

private theorem overPostPullbackIso_hom_app_star_left_snd
    (G : Functor C₀ D₀) [PreservesFiniteProducts G]
    {X Y : C₀} (f : X ⟶ Y) [PreservesPullbacksOver G Y] (A : C₀) :
    ((overPostPullbackIso G f).hom.app ((Over.star Y).obj A) ≫
        (Over.pullback (G.map f)).map
          ((overPostStarIso G Y).hom.app A) ≫
        (Over.starPullbackIsoStar (G.map f)).hom.app (G.obj A)).left ≫ prod.snd =
      ((Over.post G).map ((Over.starPullbackIsoStar f).hom.app A) ≫
        (overPostStarIso G X).hom.app A).left ≫ prod.snd := by
  simp only [Over.comp_left]
  erw [Category.assoc]
  erw [Category.assoc]
  erw [starPullbackIsoStar_hom_app_left_snd]
  have hm := (Over.mapPullbackAdj (G.map f)).counit.naturality
    ((overPostStarIso G Y).hom.app A)
  have hm' :
      ((Over.pullback (G.map f)).map ((overPostStarIso G Y).hom.app A)).left ≫
          pullback.fst ((Over.star (G.obj Y)).obj (G.obj A)).hom (G.map f) =
        pullback.fst ((Over.post G).obj ((Over.star Y).obj A)).hom (G.map f) ≫
          ((overPostStarIso G Y).hom.app A).left := by
    convert congrArg (fun q ↦ q.left) hm using 1
    all_goals simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
      Over.comp_left, Over.map_map_left, Over.map_obj_left, Over.mapPullbackAdj_counit_app,
      Over.homMk_left]
  have hm'' :
      ((Over.pullback (G.map f)).map ((overPostStarIso G Y).hom.app A)).left ≫
          pullback.fst ((Over.star (G.obj Y)).obj (G.obj A)).hom (G.map f) ≫ prod.snd =
        pullback.fst ((Over.post G).obj ((Over.star Y).obj A)).hom (G.map f) ≫
          ((overPostStarIso G Y).hom.app A).left ≫ prod.snd :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun q ↦ q ≫ prod.snd) hm').trans (Category.assoc _ _ _))
  erw [hm'']
  have hY := overPostStarIso_hom_app_left_snd G Y A
  have hY' := congrArg
    (fun q ↦
      ((overPostPullbackIso G f).hom.app ((Over.star Y).obj A)).left ≫
        pullback.fst
          ((Over.post G).obj ((Over.star Y).obj A)).hom (G.map f) ≫ q) hY
  have hR := overPostPullbackIso_hom_app_left_fst G f ((Over.star Y).obj A)
  have hR' := congrArg (fun q ↦ q ≫ G.map prod.snd) hR
  have hf := starPullbackIsoStar_hom_app_left_snd f A
  have hfG :
      G.map ((Over.starPullbackIsoStar f).hom.app A).left ≫ G.map prod.snd =
        G.map (pullback.fst ((Over.star Y).obj A).hom f) ≫ G.map prod.snd := by
    calc
      _ = G.map
          (((Over.starPullbackIsoStar f).hom.app A).left ≫ prod.snd) :=
        (G.map_comp _ _).symm
      _ = G.map (pullback.fst ((Over.star Y).obj A).hom f ≫ prod.snd) :=
        congrArg G.map hf
      _ = _ := G.map_comp _ _
  have hX := overPostStarIso_hom_app_left_snd G X A
  have hX' := congrArg
    (fun q ↦
      ((Over.post G).map ((Over.starPullbackIsoStar f).hom.app A)).left ≫ q) hX
  have h₁ := hY'.trans (Category.assoc _ _ _).symm
  have h₂ := h₁.trans hR'
  have h₃ := h₂.trans hfG.symm
  have h₄ := h₃.trans hX'.symm
  exact h₄.trans (Category.assoc _ _ _).symm

/-- For finite-product-preserving `G` preserving pullbacks over `Y`, the two maps between
the image of the pulled-back constant object and the constant object over `G.obj X` agree:
`(overPostPullbackIso G f).hom.app ((Over.star Y).obj A) ≫
(Over.pullback (G.map f)).map ((overPostStarIso G Y).hom.app A) ≫
(Over.starPullbackIsoStar (G.map f)).hom.app (G.obj A) =
(Over.post G).map ((Over.starPullbackIsoStar f).hom.app A) ≫
(overPostStarIso G X).hom.app A`.
All products and pullbacks in these canonical constant-object comparisons are limit-chosen. -/
theorem overPostPullbackIso_hom_app_star
    (G : C₀ ⥤ D₀) [PreservesFiniteProducts G]
    {X Y : C₀} (f : X ⟶ Y) [PreservesPullbacksOver G Y] (A : C₀) :
    (overPostPullbackIso G f).hom.app ((Over.star Y).obj A) ≫
        (Over.pullback (G.map f)).map
          ((overPostStarIso G Y).hom.app A) ≫
        (Over.starPullbackIsoStar (G.map f)).hom.app (G.obj A) =
      (Over.post G).map ((Over.starPullbackIsoStar f).hom.app A) ≫
        (overPostStarIso G X).hom.app A := by
  apply Over.OverMorphism.ext
  apply prod.hom_ext
  · exact overPostPullbackIso_hom_app_star_left_fst G f A
  · exact overPostPullbackIso_hom_app_star_left_snd G f A

/-- For finite-product-preserving `G` preserving pullbacks over `Y`, the canonical isomorphisms
for the image of a pulled-back constant object satisfy
`(overPostPullbackIso G f).app ((Over.star Y).obj A) ≪≫
(Over.pullback (G.map f)).mapIso ((overPostStarIso G Y).app A) ≪≫
(Over.starPullbackIsoStar (G.map f)).app (G.obj A) =
(Over.post G).mapIso ((Over.starPullbackIsoStar f).app A) ≪≫ (overPostStarIso G X).app A`.
The products and pullbacks are limit-chosen, and the equation includes the inverse maps. -/
theorem overPostPullbackIso_app_star
    (G : C₀ ⥤ D₀) [PreservesFiniteProducts G]
    {X Y : C₀} (f : X ⟶ Y) [PreservesPullbacksOver G Y] (A : C₀) :
    (overPostPullbackIso G f).app ((Over.star Y).obj A) ≪≫
        (Over.pullback (G.map f)).mapIso ((overPostStarIso G Y).app A) ≪≫
        (Over.starPullbackIsoStar (G.map f)).app (G.obj A) =
      (Over.post G).mapIso ((Over.starPullbackIsoStar f).app A) ≪≫
        (overPostStarIso G X).app A := by
  apply Iso.ext
  exact overPostPullbackIso_hom_app_star G f A

end ConstantObjectsPullback

end CategoryTheory
