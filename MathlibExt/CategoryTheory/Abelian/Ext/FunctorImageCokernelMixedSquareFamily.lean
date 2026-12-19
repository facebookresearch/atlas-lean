/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientFamily
public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelSquareFamily

/-!
# Interchange of coefficient cospans and exact functor squares

Two exact functor squares carrying a coefficient transformation give a map
of the corresponding mixed-endpoint cokernel families. The compatibility
square is an actual equality of natural transformations; it earns image
stability and the two interchange equations with the diagonal quotient
comparisons. Native universe lifts retain the independent target Ext worlds.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD uC₁ vC₁ uD₁ vD₁ eC eD eC₁ eD₁ w

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {C₁ : Type uC₁} [Category.{vC₁} C₁] [Abelian C₁] [HasExt.{eC₁} C₁]
  {D₁ : Type uD₁} [Category.{vD₁} D₁] [Abelian D₁] [HasExt.{eD₁} D₁]
  {F G : C ⥤ D} {F₁ G₁ : C₁ ⥤ D₁}
  [F.Additive] [G.Additive] [F₁.Additive] [G₁.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  (A : C ⥤ C₁) (B : D ⥤ D₁) [A.Additive] [B.Additive]
  [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  [PreservesFiniteLimits B] [PreservesFiniteColimits B]
  (θF : F ⋙ B ≅ A ⋙ F₁) (θG : G ⋙ B ≅ A ⋙ G₁)
  (α : F ⟶ G) (α₁ : F₁ ⟶ G₁)
  (h : θF.hom ≫ whiskerLeft A α₁ = whiskerRight α B ≫ θG.hom)

private theorem mixedSquare_corner (X : C) :
    θF.hom.app X ≫ α₁.app (A.obj X) = B.map (α.app X) ≫ θG.hom.app X := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] using
    congrArg (fun η => η.app X) h

private theorem mixedSquare_inv_corner (X : C) :
    θF.inv.app X ≫ B.map (α.app X) = α₁.app (A.obj X) ≫ θG.inv.app X := by
  apply (cancel_mono (θG.hom.app X)).1
  rw [Category.assoc, ← mixedSquare_corner A B θF θG α α₁ h,
    Iso.inv_hom_id_app_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private def mixedSquareHom (X Y : C) (n : ℕ) :
    Ext.{eD} (F.obj X) (G.obj Y) n →+
      Ext.{eD₁} (F₁.obj (A.obj X)) (G₁.obj (A.obj Y)) n :=
  ((Ext.mk₀ (θG.hom.app Y)).postcomp (F₁.obj (A.obj X)) (add_zero n)).comp
    (((Ext.mk₀ (θF.inv.app X)).precomp (B.obj (G.obj Y)) (zero_add n)).comp
      (B.mapExtAddHom (F.obj X) (G.obj Y) n))

private theorem mixedSquareHom_source {X Y : C} {n : ℕ} (a : Ext.{eC} X Y n) :
    mixedSquareHom A B θF θG X Y n
      ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) =
        ((a.mapExactFunctor A).mapExactFunctor F₁).comp
          (Ext.mk₀ (α₁.app (A.obj Y))) (add_zero n) := by
  have hn : ((a.mapExactFunctor F).mapExactFunctor B).comp
      (Ext.mk₀ (θF.hom.app Y)) (add_zero n) =
        (Ext.mk₀ (θF.hom.app X)).comp
          ((a.mapExactFunctor A).mapExactFunctor F₁) (zero_add n) := by
    simpa only [Ext.comp_mapExactFunctor] using
      Ext.mapExactFunctor_comp_mk₀_natTransApp a θF.hom
  change ((Ext.mk₀ (θF.inv.app X)).comp
      (((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)).mapExactFunctor B)
        (zero_add n)).comp (Ext.mk₀ (θG.hom.app Y)) (add_zero n) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [Ext.mk₀_comp_mk₀, ← mixedSquare_corner A B θF θG α α₁ h Y,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hn]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    θF.inv_hom_id_app, Ext.mk₀_id_comp]

private theorem mixedImage_square (X Y : C) (n : ℕ) :
    mixedImage α X Y n ≤ (mixedImage α₁ (A.obj X) (A.obj Y) n).comap
      (mixedSquareHom A B θF θG X Y n) := by
  rintro x ⟨a, rfl⟩
  refine ⟨a.mapExactFunctor A, ?_⟩
  exact (mixedSquareHom_source A B θF θG α α₁ h a).symm

/-- A compatible exact functor square maps the actual coefficient-image subgroup into the new one. -/
def mapMixedSquare (X Y : C) (n : ℕ) :
    MixedCokernel α X Y n →+ MixedCokernel α₁ (A.obj X) (A.obj Y) n :=
  QuotientAddGroup.map (mixedImage α X Y n) (mixedImage α₁ (A.obj X) (A.obj Y) n)
    (mixedSquareHom A B θF θG X Y n) (mixedImage_square A B θF θG α α₁ h X Y n)

/-- The mixed-square map computes through the actual target functor and both given endpoint isomorphisms. -/
@[simp]
theorem mapMixedSquare_mk (X Y : C) (n : ℕ) (a : Ext.{eD} (F.obj X) (G.obj Y) n) :
    mapMixedSquare A B θF θG α α₁ h X Y n (a : MixedCokernel α X Y n) =
      (((Ext.mk₀ (θF.inv.app X)).comp (a.mapExactFunctor B) (zero_add n)).comp
        (Ext.mk₀ (θG.hom.app Y)) (add_zero n) :
          MixedCokernel α₁ (A.obj X) (A.obj Y) n) := rfl

/-- The left coefficient leg and the actual exact-functor square satisfy interchange. -/
theorem mapMixedSquare_fromLeft (X Y : C) (n : ℕ) :
    (mapMixedSquare A B θF θG α α₁ h X Y n).comp (fromLeft α X Y n) =
      (fromLeft α₁ (A.obj X) (A.obj Y) n).comp
        (mapSquare F A B F₁ θF X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  rw [fromLeft_mk, mapMixedSquare_mk, mapSquare_mk, fromLeft_mk]
  apply congrArg (fun z => (z : MixedCokernel α₁ (A.obj X) (A.obj Y) n))
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [Ext.mk₀_comp_mk₀, ← mixedSquare_corner A B θF θG α α₁ h Y,
    ← Ext.mk₀_comp_mk₀]

/-- The right coefficient leg satisfies the other interchange square, using the earned inverse corner. -/
theorem mapMixedSquare_fromRight (X Y : C) (n : ℕ) :
    (mapMixedSquare A B θF θG α α₁ h X Y n).comp (fromRight α X Y n) =
      (fromRight α₁ (A.obj X) (A.obj Y) n).comp
        (mapSquare G A B G₁ θG X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  rw [fromRight_mk, mapMixedSquare_mk, mapSquare_mk, fromRight_mk]
  apply congrArg (fun z => (z : MixedCokernel α₁ (A.obj X) (A.obj Y) n))
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [Ext.mk₀_comp_mk₀_assoc, mixedSquare_inv_corner A B θF θG α α₁ h X,
    ← Ext.mk₀_comp_mk₀_assoc]

private theorem mapMixedSquare_endpoint (n : ℕ) {P Q : Cᵒᵖ × C} (f : P ⟶ Q)
    (q : MixedCokernel α P.1.unop P.2 n) :
    mapMixedSquare A B θF θG α α₁ h Q.1.unop Q.2 n
        (((mixedFamily α n).map f).hom q) =
      ((Functor.prod A.op A ⋙ mixedFamily α₁ n).map f).hom
        (mapMixedSquare A B θF θG α α₁ h P.1.unop P.2 n q) := by
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  rw [mixedFamily_map_mk, mapMixedSquare_mk, mapMixedSquare_mk]
  change _ = ((mixedFamily α₁ n).map ((Functor.prod A.op A).map f)).hom _
  rw [mixedFamily_map_mk]
  apply congrArg (fun z => (z : MixedCokernel α₁ (A.obj Q.1.unop) (A.obj Q.2) n))
  have hl : θF.inv.app Q.1.unop ≫ B.map (F.map f.1.unop) =
      F₁.map (A.map f.1.unop) ≫ θF.inv.app P.1.unop := by
    simpa only [Functor.comp_map] using (θF.inv.naturality f.1.unop).symm
  have hr : B.map (G.map f.2) ≫ θG.hom.app Q.2 =
      θG.hom.app P.2 ≫ G₁.map (A.map f.2) := by
    simpa only [Functor.comp_map] using θG.hom.naturality f.2
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀, hl, hr]
  simp only [Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero]

/-- Compatible coefficient and exact-functor squares give a natural map of the lifted mixed families. -/
def mixedSquareFamily (n : ℕ) :
    mixedFamily α n ⋙ AddCommGrpCat.uliftFunctor.{max w eD eD₁, eD} ⟶
      (Functor.prod A.op A ⋙ mixedFamily α₁ n) ⋙
        AddCommGrpCat.uliftFunctor.{max w eD eD₁, eD₁} where
  app P := AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((mapMixedSquare A B θF θG α α₁ h P.1.unop P.2 n).comp
        AddEquiv.ulift.toAddMonoidHom))
  naturality {P Q} f := by
    ext q
    apply ULift.ext
    exact mapMixedSquare_endpoint A B θF θG α α₁ h n f q.down

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
