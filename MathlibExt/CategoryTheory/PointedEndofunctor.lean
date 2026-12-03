/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Adapted from `SyntheticGeometry/CategoryTheory/Cohesive/PointedFactorization.lean`.
Author: Tsutomu Okano. Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.CategoryTheory.NatIso

/-!
# Factorization through a natural unit

For an endofunctor `F` and a natural unit `η : 𝟭 C ⟶ F`, a target with invertible
`η.app Y` admits the extension `F.map f ≫ inv (η.app Y)`. Naturality gives its
unit equation and compatibility with precomposition and postcomposition.

Uniqueness, and hence the Hom equivalence `(F.obj X ⟶ Y) ≃ (X ⟶ Y)`, requires
only the additional source equation `F.map (η.app X) = η.app (F.obj X)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CategoryTheory.PointedEndofunctor

universe u v

variable {C : Type u} [Category.{v} C] (F : C ⥤ C) (η : 𝟭 C ⟶ F)

/-- For `f : X ⟶ Y` with invertible `η.app Y`, define
`factor F η f = F.map f ≫ inv (η.app Y)`. -/
def factor {X Y : C} [hY : IsIso (η.app Y)] (f : X ⟶ Y) : F.obj X ⟶ Y :=
  F.map f ≫ @inv C _ Y (F.obj Y) (η.app Y) hY

/-- The factorization satisfies `η.app X ≫ factor F η f = f` by naturality of `η`. -/
@[reassoc]
theorem unit_factor {X Y : C} [IsIso (η.app Y)] (f : X ⟶ Y) :
    η.app X ≫ factor F η f = f := by
  rw [factor, ← Category.assoc, ← η.naturality, Category.assoc]
  simp

/-- If `F.map (η.app X) = η.app (F.obj X)` and `η.app X ≫ g = f`, then
`g = factor F η f`, provided `η.app Y` is invertible. -/
theorem factor_unique {X Y : C} [hY : IsIso (η.app Y)]
    (mapUnit : F.map (η.app X) = η.app (F.obj X)) (f : X ⟶ Y)
    (g : F.obj X ⟶ Y) (hg : η.app X ≫ g = f) : g = factor F η f := by
  apply (cancel_mono (η.app Y)).1
  change g ≫ η.app Y =
    (F.map f ≫ @inv C _ Y (F.obj Y) (η.app Y) hY) ≫ η.app Y
  have hcancel : (F.map f ≫ @inv C _ Y (F.obj Y) (η.app Y) hY) ≫ η.app Y = F.map f := by
    simp
  rw [hcancel]
  have hn : g ≫ η.app Y = η.app (F.obj X) ≫ F.map g := by
    simpa using η.naturality g
  have hm : η.app (F.obj X) ≫ F.map g = F.map (η.app X) ≫ F.map g :=
    congrArg (fun k ↦ k ≫ F.map g) mapUnit.symm
  have hc : F.map (η.app X) ≫ F.map g = F.map (η.app X ≫ g) :=
    (F.map_comp (η.app X) g).symm
  exact hn.trans (hm.trans (hc.trans (congrArg F.map hg)))

/-- Precomposition `g ↦ η.app X ≫ g` gives `(F.obj X ⟶ Y) ≃ (X ⟶ Y)`.
Its inverse is `factor F η`, under source coherence and invertibility of `η.app Y`. -/
def homEquiv {X Y : C} [IsIso (η.app Y)]
    (mapUnit : F.map (η.app X) = η.app (F.obj X)) :
    (F.obj X ⟶ Y) ≃ (X ⟶ Y) where
  toFun g := η.app X ≫ g
  invFun := factor F η
  left_inv g := (factor_unique F η mapUnit _ g rfl).symm
  right_inv := unit_factor F η

/-- Factorization satisfies `factor F η (h ≫ f) = F.map h ≫ factor F η f`. -/
theorem factor_precomp {W X Y : C} [IsIso (η.app Y)] (h : W ⟶ X) (f : X ⟶ Y) :
    factor F η (h ≫ f) = F.map h ≫ factor F η f := by
  rw [factor, factor, F.map_comp, Category.assoc]

/-- For targets with invertible units,
`factor F η (f ≫ g) = factor F η f ≫ g`. -/
@[reassoc]
theorem factor_comp {X Y Z : C} [IsIso (η.app Y)] [IsIso (η.app Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z) : factor F η (f ≫ g) = factor F η f ≫ g := by
  have hg : F.map g ≫ inv (η.app Z) = inv (η.app Y) ≫ g := by
    apply (cancel_epi (η.app Y)).1
    rw [← Category.assoc, ← η.naturality g, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, ← Category.assoc,
      IsIso.hom_inv_id, Category.id_comp]
    rfl
  rw [factor, factor, F.map_comp, Category.assoc, hg, ← Category.assoc]

end CategoryTheory.PointedEndofunctor
