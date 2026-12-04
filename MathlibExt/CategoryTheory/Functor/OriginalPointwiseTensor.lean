/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Whiskering

/-!
# Pointwise application of an original tensor bifunctor

A diagram and a fixed second argument are paired at every original index.
The original bifunctor then retains both diagram and coefficient maps,
with no Cartesian structure or tensor-cofibrancy premise on its target.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe uI vI uD vD uE vE uF vF

namespace CategoryTheory.Functor.OriginalPointwiseTensor
open CategoryTheory
variable {I : Type uI} [Category.{vI} I]
  {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
  {F : Type uF} [Category.{vF} F]

/-- The original diagram is paired with precisely the constant original second argument. -/
def constantPair (S : I ⥤ D) (Y : E) : I ⥤ D × E where
  obj i := (S.obj i, Y)
  map f := (S.map f, 𝟙 Y)
  map_id i := by
    apply Prod.ext
    · exact S.map_id i
    · rfl
  map_comp f g := by
    apply Prod.ext
    · exact S.map_comp f g
    · exact (Category.id_comp (𝟙 Y)).symm

/-- Both original maps are kept in the actual product-category diagram. -/
def pairFunctor : (I ⥤ D) × E ⥤ I ⥤ D × E where
  obj X := constantPair X.1 X.2
  map {X Y} f :=
    { app := fun i => (f.1.app i, f.2)
      naturality := fun i j a => by
        apply Prod.ext
        · exact f.1.naturality a
        · exact (Category.id_comp f.2).trans (Category.comp_id f.2).symm }
  map_id X := by
    apply NatTrans.ext
    funext i
    apply Prod.ext <;> rfl
  map_comp f g := by
    apply NatTrans.ext
    funext i
    apply Prod.ext <;> rfl

/-- Pointwise tensoring is constructed from the entire original tensor bifunctor. -/
def pointwise (H : D ⥤ E ⥤ F) : (I ⥤ D) × E ⥤ I ⥤ F :=
  pairFunctor ⋙ (Functor.whiskeringRight I (D × E) F).obj (Functor.uncurry.obj H)

/-- Every original object and index is retained. -/
theorem pointwise_obj (H : D ⥤ E ⥤ F) (S : I ⥤ D) (Y : E) (i : I) :
    ((pointwise H).obj (S, Y)).obj i = (H.obj (S.obj i)).obj Y := rfl

/-- An original index map is the whole original first-variable tensor map. -/
theorem pointwise_obj_map (H : D ⥤ E ⥤ F) (S : I ⥤ D) (Y : E)
    {i j : I} (f : i ⟶ j) :
    ((pointwise H).obj (S, Y)).map f = (H.map (S.map f)).app Y := by
  change (H.map (S.map f)).app Y ≫ (H.obj (S.obj j)).map (𝟙 Y) = _
  rw [Functor.map_id, Category.comp_id]

/-- Both complete original argument maps occur in the same pointwise tensor component. -/
theorem pointwise_map_app (H : D ⥤ E ⥤ F) {S S' : I ⥤ D} {Y Y' : E}
    (t : S ⟶ S') (g : Y ⟶ Y') (i : I) :
    ((pointwise (I := I) H).map (X := (S, Y)) (Y := (S', Y')) (t, g)).app i =
      (H.map (t.app i)).app Y ≫ (H.obj (S'.obj i)).map g := rfl

end CategoryTheory.Functor.OriginalPointwiseTensor
