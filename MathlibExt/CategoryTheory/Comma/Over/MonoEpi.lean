/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Postcomposition along monomorphisms and balanced slices

For a morphism `f : X ⟶ Y` in an arbitrary category, the postcomposition functor
`Over.map f : Over X ⥤ Over Y` is faithful, and it is full when `f` is a monomorphism
(`Over.map_full_of_mono`). If the category has pushouts and is balanced, then every slice
`Over X` is balanced (`Over.balanced`), so a faithful functor out of a slice reflects
isomorphisms by Mathlib's `reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms`.
-/

@[expose] public section

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C]

/-- For any morphism `f : X ⟶ Y`, the functor `Over.map f : Over X ⥤ Over Y` is faithful: a
morphism of `Over X` is determined by its underlying morphism `left`. -/
instance map_faithful {X Y : C} (f : X ⟶ Y) : (Over.map f).Faithful where
  map_injective {_ _} _ _ h := by
    ext
    have h' := congrArg CommaMorphism.left h
    exact h'

/-- For a monomorphism `f : X ⟶ Y`, the functor `Over.map f : Over X ⥤ Over Y` is full: a
morphism `k : (Over.map f).obj U ⟶ (Over.map f).obj V` satisfies `k.left ≫ V.hom = U.hom`
after cancelling `f`, so `k` is the image of `Over.homMk k.left`. -/
instance map_full_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : (Over.map f).Full where
  map_surjective {U V} k :=
    ⟨Over.homMk k.left (by
      rw [← cancel_mono f, Category.assoc]
      exact Over.w k), by ext; rfl⟩

/-- In a balanced category `C` with pushouts, every slice `Over X` is balanced: a morphism of
`Over X` that is both a monomorphism and an epimorphism has underlying morphism both a
monomorphism and an epimorphism of `C`, hence an isomorphism. -/
instance balanced [Limits.HasPushouts C] [Balanced C] (X : C) : Balanced (Over X) where
  isIso_of_mono_of_epi f _ _ := by
    have : Mono f.left := Over.mono_left_of_mono f
    have : Epi f.left := Over.epi_left_of_epi f
    have : IsIso f.left := isIso_of_mono_of_epi f.left
    have : IsIso ((Over.forget X).map f) := by
      change IsIso f.left
      infer_instance
    exact isIso_of_reflects_iso f (Over.forget X)

end CategoryTheory.Over
