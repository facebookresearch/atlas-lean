/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Native Ext squares of actual mapped-resolution coefficient transformations

The augmented original coefficient map gives the native source action on
Ext. Native exact-functor naturality identifies it with coefficient
postcomposition of the original transported Ext class. Source maps and
higher products retain their original native order. No Ext comparison
or desired coefficient square is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w'} D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {X Y Z : C} (P : ProjectiveResolution X)

/-- The actual native coefficient cochain map earns the original Ext naturality square. -/
theorem coefficientNatTrans_chainExtAction (τ : F ⟶ G) (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Y) n (α.mapExactFunctor G) =
      (α.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  rw [chainExtAction_of_hom]
  exact (Ext.mapExactFunctor_comp_mk₀_natTransApp α τ).symm

/-- The actual coefficient square retains a further original coefficient morphism. -/
theorem coefficientNatTrans_chainExtAction_coefficient (τ : F ⟶ G) (n : ℕ)
    (α : Ext.{w} X Y n) (f : Y ⟶ Z) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Z) n
        ((α.comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor G) =
      ((α.mapExactFunctor F).comp (Ext.mk₀ (F.map f)) (add_zero n)).comp
        (Ext.mk₀ (τ.app Z)) (add_zero n) := by
  rw [coefficientNatTrans_chainExtAction, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- The actual coefficient transformation retains every original higher Yoneda product. -/
theorem coefficientNatTrans_chainExtAction_product (τ : F ⟶ G)
    (p q t : ℕ) (h : p + q = t) (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Z) t
        ((α.comp β h).mapExactFunctor G) =
      ((α.mapExactFunctor F).comp (β.mapExactFunctor F) h).comp
        (Ext.mk₀ (τ.app Z)) (add_zero t) := by
  rw [coefficientNatTrans_chainExtAction, Ext.mapExactFunctor_comp]

/-- Native degree zero is the actual original source/coefficient naturality square. -/
theorem coefficientNatTrans_chainExtAction_mk₀ (τ : F ⟶ G) (f : X ⟶ Y) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Y) 0 (Ext.mk₀ (G.map f)) =
      Ext.mk₀ (F.map f ≫ τ.app Y) := by
  have h := coefficientNatTrans_chainExtAction P τ 0 (Ext.mk₀ f)
  simpa only [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀] using h

/-- Any actual original augmented map gives the same native coefficient Ext square. -/
theorem coefficientNatTrans_chainExtAction_of_hom (τ : F ⟶ G)
    (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P)
      (G.mapProjectiveResolution P) (τ.app X)) (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        φ.hom (G.obj Y) n (α.mapExactFunctor G) =
      (α.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  rw [chainExtAction_of_hom]
  exact (Ext.mapExactFunctor_comp_mk₀_natTransApp α τ).symm

end CategoryTheory.ProjectiveResolution
