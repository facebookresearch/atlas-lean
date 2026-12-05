/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonDiagram
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

/-!
# Strict-prefix colimits of completed comparison stages

At an original strict limit, the original two prefix colimits identify the
induced comparison with the original stage comparison and the induced
completion with its actual cocone leg. The resulting pushout isomorphism
transports the whole completed prefix cocone to the original stage point.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
universe u v w
open CategoryTheory Limits
namespace HomotopicalAlgebra.CompletedComparisonContinuity

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  {O : Type w} [LinearOrder O] [OrderBot O]
  {F G : O ⥤ C} [F.IsWellOrderContinuous] [G.IsWellOrderContinuous]
  (α : F ⟶ G) (d : Cocone F)

omit [HasPushouts C] [F.IsWellOrderContinuous] [G.IsWellOrderContinuous] in
abbrev inclusion (j : O) := (Set.principalSegIio j).monotone.functor
omit [HasPushouts C] [F.IsWellOrderContinuous] [G.IsWellOrderContinuous] in
abbrev restricted (j : O) := Functor.whiskerLeft (inclusion j) α
omit [HasPushouts C] [F.IsWellOrderContinuous] [G.IsWellOrderContinuous] in
abbrev oldCocone (j : O) := (Set.principalSegIio j).cocone F
omit [HasPushouts C] [F.IsWellOrderContinuous] [G.IsWellOrderContinuous] in
abbrev largeCocone (j : O) := (Set.principalSegIio j).cocone G
omit [HasPushouts C] [G.IsWellOrderContinuous] in
abbrev oldColimit (j : O) (hj : Order.IsSuccLimit j) :=
  F.isColimitOfIsWellOrderContinuous j hj
omit [HasPushouts C] [F.IsWellOrderContinuous] in
abbrev largeColimit (j : O) (hj : Order.IsSuccLimit j) :=
  G.isColimitOfIsWellOrderContinuous j hj

omit [HasPushouts C] [G.IsWellOrderContinuous] in
abbrev comparison (j : O) (hj : Order.IsSuccLimit j) :=
  CompletedComparisonDiagram.comparison (α := restricted α j)
    (a := oldCocone (F := F) j) (ha := oldColimit (F := F) j hj) (b := largeCocone (G := G) j)
omit [HasPushouts C] [G.IsWellOrderContinuous] in
abbrev completion (j : O) (hj : Order.IsSuccLimit j) :=
  CompletedComparisonDiagram.completion (d := d.whisker (inclusion j))
    (a := oldCocone (F := F) j) (ha := oldColimit (F := F) j hj)

omit [HasPushouts C] [G.IsWellOrderContinuous] [OrderBot O] in
theorem comparison_eq (j : O) (hj : Order.IsSuccLimit j) :
    comparison α j hj = α.app j := by
  apply (oldColimit (F := F) j hj).hom_ext
  intro k
  have h : (oldCocone (F := F) j).ι.app k ≫ comparison α j hj =
      (restricted α j).app k ≫ (largeCocone (G := G) j).ι.app k :=
    (oldColimit (F := F) j hj).fac _ k
  exact h.trans (α.naturality (homOfLE k.2.le)).symm

omit [HasPushouts C] [G.IsWellOrderContinuous] [OrderBot O] in
theorem completion_eq (j : O) (hj : Order.IsSuccLimit j) :
    completion d j hj = d.ι.app j := by
  apply (oldColimit (F := F) j hj).hom_ext
  intro k
  have h : (oldCocone (F := F) j).ι.app k ≫ completion d j hj = d.ι.app k.1 :=
    (oldColimit (F := F) j hj).fac _ k
  exact h.trans (d.w (homOfLE k.2.le)).symm

abbrev prefixCocone (j : O) (hj : Order.IsSuccLimit j) :
    Cocone (inclusion j ⋙ CompletedComparisonDiagram.diagram α d) :=
  CompletedComparisonDiagram.cocone (α := restricted α j) (d := d.whisker (inclusion j))
    (a := oldCocone (F := F) j) (ha := oldColimit (F := F) j hj) (b := largeCocone (G := G) j)

def pointMap (j : O) (hj : Order.IsSuccLimit j) :
    (prefixCocone α d j hj).pt ⟶ (CompletedComparisonDiagram.diagram α d).obj j :=
  pushout.map (comparison α j hj) (completion d j hj) (α.app j) (d.ι.app j)
    (𝟙 _) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans ((comparison_eq α j hj).trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans ((completion_eq d j hj).trans (Category.id_comp _).symm))

def pointIso (j : O) (hj : Order.IsSuccLimit j) :
    (prefixCocone α d j hj).pt ≅ (CompletedComparisonDiagram.diagram α d).obj j :=
  by
    have hIso : IsIso (pointMap α d j hj) := by
      unfold pointMap
      exact @pushout.map_isIso C _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _
        (Iso.refl (G.obj j)).isIso_hom (Iso.refl d.pt).isIso_hom (Iso.refl (F.obj j)).isIso_hom
    exact @asIso C _ _ _ (pointMap α d j hj) hIso

omit [OrderBot O] [G.IsWellOrderContinuous] in
private theorem point_inl (j : O) (hj : Order.IsSuccLimit j) :
    pushout.inl (comparison α j hj) (completion d j hj) ≫ (pointIso α d j hj).hom =
      pushout.inl (α.app j) (d.ι.app j) := by
  change pushout.inl _ _ ≫ pointMap α d j hj = _
  dsimp only [pointMap, pushout.map]
  exact (pushout.inl_desc _ _ _).trans (Category.id_comp _)

omit [OrderBot O] [G.IsWellOrderContinuous] in
private theorem point_inr (j : O) (hj : Order.IsSuccLimit j) :
    pushout.inr (comparison α j hj) (completion d j hj) ≫ (pointIso α d j hj).hom =
      pushout.inr (α.app j) (d.ι.app j) := by
  change pushout.inr _ _ ≫ pointMap α d j hj = _
  dsimp only [pointMap, pushout.map]
  exact (pushout.inr_desc _ _ _).trans (Category.id_comp _)

def coconeIso (j : O) (hj : Order.IsSuccLimit j) :
    prefixCocone α d j hj ≅
      (Set.principalSegIio j).cocone (CompletedComparisonDiagram.diagram α d) :=
  Cocone.ext (pointIso α d j hj) (fun k => by
    apply pushout.hom_ext
    · have h : pushout.inl (α.app k.1) (d.ι.app k.1) ≫
          (prefixCocone α d j hj).ι.app k = G.map (homOfLE k.2.le) ≫
            pushout.inl (comparison α j hj) (completion d j hj) := pushout.inl_desc _ _ _
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (fun leg => leg ≫ (pointIso α d j hj).hom) h).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun leg => G.map (homOfLE k.2.le) ≫ leg) (point_inl α d j hj)).trans
            (CompletedComparisonDiagram.map_inl α d (homOfLE k.2.le)).symm))
    · have h : pushout.inr (α.app k.1) (d.ι.app k.1) ≫
          (prefixCocone α d j hj).ι.app k =
            pushout.inr (comparison α j hj) (completion d j hj) := pushout.inr_desc _ _ _
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (fun leg => leg ≫ (pointIso α d j hj).hom) h).trans
        ((point_inr α d j hj).trans
          (CompletedComparisonDiagram.map_inr α d (homOfLE k.2.le)).symm))

/-- The completed strict prefix has its full colimit universal property at the exact stage point. -/
def prefixIsColimit (j : O) (hj : Order.IsSuccLimit j) :
    IsColimit ((Set.principalSegIio j).cocone (CompletedComparisonDiagram.diagram α d)) := by
  let b₀ : Set.Iio j := ⟨⊥, hj.bot_lt⟩
  let rooted : ∀ k : Set.Iio j, b₀ ⟶ k := fun _ => homOfLE bot_le
  exact IsColimit.ofIsoColimit
    (CompletedComparisonDiagram.isColimit (restricted α j) (d.whisker (inclusion j))
      (oldCocone (F := F) j) (oldColimit (F := F) j hj)
      (largeCocone (G := G) j) (largeColimit (G := G) j hj) b₀ rooted) (coconeIso α d j hj)

/-- Completion preserves continuity using the original two full prefix colimit proofs. -/
theorem wellOrderContinuous : (CompletedComparisonDiagram.diagram α d).IsWellOrderContinuous :=
  ⟨fun j hj => ⟨prefixIsColimit α d j hj⟩⟩

end HomotopicalAlgebra.CompletedComparisonContinuity
