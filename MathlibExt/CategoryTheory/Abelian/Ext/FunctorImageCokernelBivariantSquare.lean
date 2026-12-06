/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelBivariant
public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelMixedSquareFamily

/-!
# Bivariant coefficients and exact functor squares

An exact functor square at each coefficient endpoint, together with the
three actual coefficient squares, transports a bivariant mixed quotient
map. The composite coefficient square is derived from those three squares.
It is not an assumed equality between the resulting quotient maps.

Both endpoint actions use native Yoneda composition. The two target Ext
worlds remain independent; native universe lifts put the family comparison
in a common additive category. No preservation of injectives, coefficient
inverse or invertibility of the quotient comparison is required.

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
  {F₀ F G G₀ : C ⥤ D} {F₀' F' G' G₀' : C₁ ⥤ D₁}
  [F₀.Additive] [F.Additive] [G.Additive] [G₀.Additive]
  [F₀'.Additive] [F'.Additive] [G'.Additive] [G₀'.Additive]
  [PreservesFiniteLimits F₀] [PreservesFiniteColimits F₀]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]
  [PreservesFiniteLimits F₀'] [PreservesFiniteColimits F₀']
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  [PreservesFiniteLimits G₀'] [PreservesFiniteColimits G₀']
  (A : C ⥤ C₁) (B : D ⥤ D₁) [A.Additive] [B.Additive]
  [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  [PreservesFiniteLimits B] [PreservesFiniteColimits B]
  (θ₀ : F₀ ⋙ B ≅ A ⋙ F₀') (θF : F ⋙ B ≅ A ⋙ F')
  (θG : G ⋙ B ≅ A ⋙ G') (θ₁ : G₀ ⋙ B ≅ A ⋙ G₀')
  (l : F₀ ⟶ F) (α : F ⟶ G) (r : G ⟶ G₀)
  (l' : F₀' ⟶ F') (α' : F' ⟶ G') (r' : G' ⟶ G₀')
  (hl : θ₀.hom ≫ whiskerLeft A l' = whiskerRight l B ≫ θF.hom)
  (hα : θF.hom ≫ whiskerLeft A α' = whiskerRight α B ≫ θG.hom)
  (hr : θG.hom ≫ whiskerLeft A r' = whiskerRight r B ≫ θ₁.hom)

private theorem coefficient_left_corner (X : C) :
    θ₀.hom.app X ≫ l'.app (A.obj X) = B.map (l.app X) ≫ θF.hom.app X := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] using
    congrArg (fun η => η.app X) hl

private theorem coefficient_middle_corner (X : C) :
    θF.hom.app X ≫ α'.app (A.obj X) = B.map (α.app X) ≫ θG.hom.app X := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] using
    congrArg (fun η => η.app X) hα

private theorem coefficient_right_corner (X : C) :
    θG.hom.app X ≫ r'.app (A.obj X) = B.map (r.app X) ≫ θ₁.hom.app X := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] using
    congrArg (fun η => η.app X) hr

/-- The composite coefficient is compatible with the exact functor square because each of its three actual factors is compatible. -/
theorem bivariantCoefficient_square :
    θ₀.hom ≫ whiskerLeft A (bivariantCoefficient α' l' r') =
      whiskerRight (bivariantCoefficient α l r) B ≫ θ₁.hom := by
  apply NatTrans.ext
  intro X
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    bivariantCoefficient, B.map_comp, Category.assoc]
  rw [← Category.assoc, coefficient_left_corner A B θ₀ θF l l' hl X,
    Category.assoc, ← Category.assoc (θF.hom.app X),
    coefficient_middle_corner A B θF θG α α' hα X,
    Category.assoc, coefficient_right_corner A B θG θ₁ r r' hr X]
  simp only [Category.assoc]

private theorem coefficient_left_inverse_corner (X : C) :
    θ₀.inv.app X ≫ B.map (l.app X) = l'.app (A.obj X) ≫ θF.inv.app X := by
  apply (cancel_mono (θF.hom.app X)).1
  calc
    (θ₀.inv.app X ≫ B.map (l.app X)) ≫ θF.hom.app X =
        θ₀.inv.app X ≫ (θ₀.hom.app X ≫ l'.app (A.obj X)) := by
      rw [Category.assoc, ← coefficient_left_corner A B θ₀ θF l l' hl X]
    _ = l'.app (A.obj X) := by
      rw [Iso.inv_hom_id_app_assoc]
    _ = (l'.app (A.obj X) ≫ θF.inv.app X) ≫ θF.hom.app X := by
      rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Exact-square transport commutes with the actual bivariant map. The target square is derived, and all endpoint isomorphisms belong to the original functor squares. -/
theorem mapMixedSquare_bivariant (X Y : C) (n : ℕ) :
    (mapMixedSquare A B θ₀ θ₁
      (bivariantCoefficient α l r) (bivariantCoefficient α' l' r')
      (bivariantCoefficient_square A B θ₀ θF θG θ₁ l α r l' α' r' hl hα hr)
      X Y n).comp (bivariantMap α l r X Y n) =
    (bivariantMap α' l' r' (A.obj X) (A.obj Y) n).comp
      (mapMixedSquare A B θF θG α α' hα X Y n) := by
  apply DFunLike.ext
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  simp only [AddMonoidHom.comp_apply, bivariantMap_mk, mapMixedSquare_mk]
  apply congrArg (fun t =>
    (t : MixedCokernel (bivariantCoefficient α' l' r') (A.obj X) (A.obj Y) n))
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀,
    coefficient_left_inverse_corner A B θ₀ θF l l' hl X,
    ← coefficient_right_corner A B θG θ₁ r r' hr Y]
  simp only [← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

/-- Bivariant naturality holds over the full two-endpoint family, with independent Ext universes in a common native lift. -/
theorem mixedSquareFamily_bivariant (n : ℕ) :
    let U₀ := AddCommGrpCat.uliftFunctor.{max w eD eD₁, eD}
    let U₁ := AddCommGrpCat.uliftFunctor.{max w eD eD₁, eD₁}
    whiskerRight (bivariantFamilyMap α l r n) U₀ ≫
        mixedSquareFamily A B θ₀ θ₁
          (bivariantCoefficient α l r) (bivariantCoefficient α' l' r')
          (bivariantCoefficient_square A B θ₀ θF θG θ₁ l α r l' α' r' hl hα hr) n =
      mixedSquareFamily A B θF θG α α' hα n ≫
        whiskerRight
          (whiskerLeft (Functor.prod A.op A) (bivariantFamilyMap α' l' r' n)) U₁ := by
  dsimp only
  apply NatTrans.ext
  intro P
  apply AddCommGrpCat.ext
  intro q
  apply ULift.ext
  change
    mapMixedSquare A B θ₀ θ₁
        (bivariantCoefficient α l r) (bivariantCoefficient α' l' r')
        (bivariantCoefficient_square A B θ₀ θF θG θ₁ l α r l' α' r' hl hα hr)
        P.1.unop P.2 n (bivariantMap α l r P.1.unop P.2 n q.down) =
      bivariantMap α' l' r' (A.obj P.1.unop) (A.obj P.2) n
        (mapMixedSquare A B θF θG α α' hα P.1.unop P.2 n q.down)
  exact DFunLike.congr_fun
    (mapMixedSquare_bivariant A B θ₀ θF θG θ₁ l α r l' α' r' hl hα hr
      P.1.unop P.2 n) q.down

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
