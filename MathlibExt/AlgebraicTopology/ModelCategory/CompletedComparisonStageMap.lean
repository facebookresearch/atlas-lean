/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonDiagram

/-!
# The comparison of two completed stage diagrams over one fixed cocone

A compatible comparison of the ambient diagrams extends along the same
completion cocone. Both pushout injections determine the extension on each
stage, and naturality retains the fixed completion map at every transition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace HomotopicalAlgebra.CompletedComparisonDiagram

universe u v w vJ

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  {J : Type w} [Category.{vJ} J] {F G H : J ⥤ C}
  (α : F ⟶ G) (β : F ⟶ H) (η : G ⟶ H) (hη : α ≫ η = β)
  (d : Cocone F)

/-- At each stage, extend the given comparison by the identity of the completion. -/
def stageComparison (j : J) : (diagram α d).obj j ⟶ (diagram β d).obj j :=
  pushout.map (α.app j) (d.ι.app j) (β.app j) (d.ι.app j)
    (η.app j) (𝟙 d.pt) (𝟙 (F.obj j))
    ((NatTrans.congr_app hη j).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- On the original stage object, the comparison is the given ambient map. -/
theorem stageComparison_inl (j : J) :
    pushout.inl (α.app j) (d.ι.app j) ≫ stageComparison α β η hη d j =
      η.app j ≫ pushout.inl (β.app j) (d.ι.app j) := by
  exact pushout.inl_desc _ _ _

/-- On the same completion object, the comparison is the identity. -/
theorem stageComparison_inr (j : J) :
    pushout.inr (α.app j) (d.ι.app j) ≫ stageComparison α β η hη d j =
      pushout.inr (β.app j) (d.ι.app j) := by
  exact (pushout.inr_desc _ _ _).trans (Category.id_comp _)

/-- The comparisons on the two chosen pushout legs form a natural transformation. -/
def stageComparisonNat : diagram α d ⟶ diagram β d where
  app := stageComparison α β η hη d
  naturality i j f := by
    let qi := stageComparison α β η hη d i
    let qj := stageComparison α β η hη d j
    let a := (diagram α d).map f
    let b := (diagram β d).map f
    change a ≫ qj = qi ≫ b
    apply pushout.hom_ext
    · let l := pushout.inl (β.app j) (d.ι.app j)
      have hl : pushout.inl (α.app i) (d.ι.app i) ≫ (a ≫ qj) =
          (G.map f ≫ η.app j) ≫ l := by
        have legMap := congrArg (fun m => m ≫ qj) (map_inl α d f)
        have legCompare := congrArg (fun m => G.map f ≫ m) (stageComparison_inl α β η hη d j)
        exact (Category.assoc _ _ _).symm.trans (legMap.trans
          ((Category.assoc _ _ _).trans (legCompare.trans (Category.assoc _ _ _).symm)))
      have hr : pushout.inl (α.app i) (d.ι.app i) ≫ (qi ≫ b) =
          (η.app i ≫ H.map f) ≫ l := by
        have legCompare := congrArg (fun m => m ≫ b) (stageComparison_inl α β η hη d i)
        have legMap := congrArg (fun m => η.app i ≫ m) (map_inl β d f)
        exact (Category.assoc _ _ _).symm.trans (legCompare.trans
          ((Category.assoc _ _ _).trans (legMap.trans (Category.assoc _ _ _).symm)))
      exact hl.trans ((congrArg (fun m => m ≫ l) (η.naturality f)).trans hr.symm)
    · let r := pushout.inr (β.app j) (d.ι.app j)
      have hl : pushout.inr (α.app i) (d.ι.app i) ≫ (a ≫ qj) = r := by
        have legMap := congrArg (fun m => m ≫ qj) (map_inr α d f)
        exact (Category.assoc _ _ _).symm.trans
          (legMap.trans (stageComparison_inr α β η hη d j))
      have hr : pushout.inr (α.app i) (d.ι.app i) ≫ (qi ≫ b) = r := by
        have legCompare := congrArg (fun m => m ≫ b) (stageComparison_inr α β η hη d i)
        exact (Category.assoc _ _ _).symm.trans (legCompare.trans (map_inr β d f))
      exact hl.trans hr.symm

end HomotopicalAlgebra.CompletedComparisonDiagram
