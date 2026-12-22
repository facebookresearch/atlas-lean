/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelFamily

/-!
# Graded source actions on Ext-image cokernel families

A source Yoneda class gives a natural transformation between the appropriate
partially evaluated cokernel families. Its degree changes the family grade.
Native Yoneda composition gives vertical composition of these transformations;
the two endpoint actions satisfy a literal interchange square with the actual
degree associator. These are actions by source classes, whose image stability
is already earned. No action by every target class or quotient ring is asserted.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open scoped CategoryTheory.Prod

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Postcomposition by a source class is natural in the remaining contravariant endpoint. -/
def postActionFamily {Y Z : C} {n d m : ℕ} (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (Functor.curry.obj (family F n)).flip.obj Y ⟶
      (Functor.curry.obj (family F m)).flip.obj Z where
  app X := AddCommGrpCat.ofHom (postFromSource F (X := X.unop) γ h)
  naturality {X X'} f := by
    ext q
    refine QuotientAddGroup.induction_on q (fun a => ?_)
    change postFromSource F γ h
        (((family F n).map (f ×ₘ 𝟙 Y)).hom (a : Cokernel F X.unop Y n)) =
      ((family F m).map (f ×ₘ 𝟙 Z)).hom
        (postFromSource F γ h (a : Cokernel F X.unop Y n))
    rw [family_map_mk, postFromSource_mk, postFromSource_mk, family_map_mk,
      F.map_id, F.map_id, Ext.comp_mk₀_id, Ext.comp_mk₀_id]
    apply congrArg (fun z => (z : Cokernel F X'.unop Z m))
    exact Ext.comp_assoc (Ext.mk₀ (F.map f.unop)) a (γ.mapExactFunctor F)
      (zero_add n) h (by simpa only [zero_add] using h)

/-- Precomposition by a source class is natural in the remaining covariant endpoint. -/
def preActionFamily {W X : C} {d n m : ℕ} (φ : Ext.{eC} W X d) (h : d + n = m) :
    (Functor.curry.obj (family F n)).obj (Opposite.op X) ⟶
      (Functor.curry.obj (family F m)).obj (Opposite.op W) where
  app Y := AddCommGrpCat.ofHom (preFromSource F (Y := Y) φ h)
  naturality {Y Y'} g := by
    ext q
    refine QuotientAddGroup.induction_on q (fun a => ?_)
    change preFromSource F φ h
        (((family F n).map (𝟙 (Opposite.op X) ×ₘ g)).hom (a : Cokernel F X Y n)) =
      ((family F m).map (𝟙 (Opposite.op W) ×ₘ g)).hom
        (preFromSource F φ h (a : Cokernel F X Y n))
    rw [family_map_mk, preFromSource_mk, preFromSource_mk, family_map_mk,
      F.map_id, F.map_id, Ext.mk₀_id_comp, Ext.mk₀_id_comp]
    apply congrArg (fun z => (z : Cokernel F W Y' m))
    exact (Ext.comp_assoc (φ.mapExactFunctor F) a (Ext.mk₀ (F.map g))
      h (add_zero n) (by simpa only [add_zero] using h)).symm

/-- The source identity induces the identity natural transformation of the partial family. -/
@[simp]
theorem postActionFamily_id (Y : C) (n : ℕ) :
    postActionFamily F (Ext.mk₀ (𝟙 Y)) (add_zero n) =
      𝟙 ((Functor.curry.obj (family F n)).flip.obj Y) := by
  ext X
  apply AddCommGrpCat.Hom.ext
  exact postFromSource_id F X.unop Y n

/-- The source identity also induces the identity from the contravariant endpoint. -/
@[simp]
theorem preActionFamily_id (X : C) (n : ℕ) :
    preActionFamily F (Ext.mk₀ (𝟙 X)) (zero_add n) =
      𝟙 ((Functor.curry.obj (family F n)).obj (Opposite.op X)) := by
  ext Y
  apply AddCommGrpCat.Hom.ext
  exact preFromSource_id F X Y n

/-- Composition of right natural source actions is the actual source Yoneda composition. -/
theorem postActionFamily_comp {Y Z T : C} {n d e : ℕ}
    (γ : Ext.{eC} Y Z d) (δ : Ext.{eC} Z T e) :
    postActionFamily F γ (n := n) rfl ≫
        postActionFamily F δ (n := n + d) rfl =
      postActionFamily F (γ.comp δ rfl) (Nat.add_assoc n d e).symm := by
  ext X
  apply AddCommGrpCat.Hom.ext
  exact postFromSource_comp F (X := X.unop) γ δ

/-- Composition of left natural source actions retains the contravariant endpoint order. -/
theorem preActionFamily_comp {V W X : C} {n d e : ℕ}
    (φ : Ext.{eC} W X d) (ψ : Ext.{eC} V W e) :
    preActionFamily F φ (n := n) rfl ≫
        preActionFamily F ψ (n := d + n) rfl =
      preActionFamily F (ψ.comp φ rfl) (Nat.add_assoc e d n) := by
  ext Y
  apply AddCommGrpCat.Hom.ext
  exact preFromSource_comp F (Y := Y) φ ψ

/-- The two graded natural actions form a literal interchange square at the endpoints. -/
theorem familyAction_interchange {W X Y Z : C} {d n e : ℕ}
    (φ : Ext.{eC} W X d) (γ : Ext.{eC} Y Z e) :
    (preActionFamily F φ (n := n) rfl).app Y ≫
        (postActionFamily F γ (n := d + n) rfl).app (Opposite.op W) =
      (postActionFamily F γ (n := n) rfl).app (Opposite.op X) ≫
        (preActionFamily F φ (Nat.add_assoc d n e).symm).app Z := by
  apply AddCommGrpCat.Hom.ext
  exact pre_postFromSource F φ γ

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
