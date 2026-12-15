/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact coefficient transport of the original chain-map Ext action

The existing native mapped projective resolutions and exact-functor Ext
maps are used directly. The actual mapped chain map descends to the
actual mapped original base map, so all graded source actions commute
with native coefficient transport. Native homotopies are retained.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w'} D]
variable (F : C ⥤ D) [F.Additive] [F.PreservesProjectiveObjects] [F.PreservesHomology]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {X Y M : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- The actual native mapped chain map retains the original mapped base morphism. -/
theorem mappedChainBaseMap (u : P.complex ⟶ Q.complex) :
    chainBaseMap (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
      ((F.mapHomologicalComplex (.down ℕ)).map u) = F.map (chainBaseMap P Q u) := by
  have h := chainBaseMap_of_hom (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
    (F.mapProjectiveResolutionHom (homOfChainMap P Q u))
  simpa only [Functor.mapProjectiveResolutionHom_hom, homOfChainMap_hom] using h

/-- Native exact-functor Ext transport retains the actual graded chain-map action. -/
theorem chainExtAction_mapExactFunctor (u : P.complex ⟶ Q.complex) (n : ℕ)
    (α : Ext.{w} Y M n) : (chainExtAction P Q u M n α).mapExactFunctor F =
      chainExtAction (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
        ((F.mapHomologicalComplex (.down ℕ)).map u) (F.obj M) n (α.mapExactFunctor F) := by
  change ((Ext.mk₀ (chainBaseMap P Q u)).comp α (zero_add n)).mapExactFunctor F =
    (Ext.mk₀ (chainBaseMap (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
      ((F.mapHomologicalComplex (.down ℕ)).map u))).comp (α.mapExactFunctor F) (zero_add n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, mappedChainBaseMap]

/-- Actual native homotopies continue to give the same graded action after coefficient transport. -/
theorem mappedChainExtAction_homotopy {u v : P.complex ⟶ Q.complex} (H : Homotopy u v)
    (n : ℕ) (α : Ext.{w'} (F.obj Y) (F.obj M) n) :
    chainExtAction (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
        ((F.mapHomologicalComplex (.down ℕ)).map u) (F.obj M) n α =
      chainExtAction (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
        ((F.mapHomologicalComplex (.down ℕ)).map v) (F.obj M) n α :=
  chainExtAction_homotopy _ _ (F.mapHomotopy H) n α

/-- The original coefficient-morphism square survives the native exact transport. -/
theorem chainExtAction_map_coefficient {M N : C} (u : P.complex ⟶ Q.complex)
    (n : ℕ) (α : Ext.{w} Y M n) (f : M ⟶ N) :
    (chainExtAction P Q u N n (α.comp (Ext.mk₀ f) (add_zero n))).mapExactFunctor F =
      ((chainExtAction P Q u M n α).mapExactFunctor F).comp
        (Ext.mk₀ (F.map f)) (add_zero n) := by
  rw [chainExtAction_coefficient, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- Native transport of higher products uses the actual chain-map action on the first factor. -/
theorem chainExtAction_map_product {Z : C} (u : P.complex ⟶ Q.complex)
    (p q t : ℕ) (h : p + q = t) (α : Ext.{w} Y Z p) (β : Ext.{w} Z M q) :
    (chainExtAction P Q u M t (α.comp β h)).mapExactFunctor F =
      ((chainExtAction P Q u Z p α).mapExactFunctor F).comp (β.mapExactFunctor F) h := by
  rw [chainExtAction_product, Ext.mapExactFunctor_comp]

end CategoryTheory.ProjectiveResolution
