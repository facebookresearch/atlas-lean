/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Constant diagrams and evaluation at an actual initial object

The unique original maps from the initial indexing object reconstruct each
natural transformation from a constant diagram. This proves the full
constant/evaluation adjunction without choosing a colimit or a Kan extension.
-/


@[expose] public section

set_option autoImplicit false
noncomputable section
universe uJ vJ uC vC

open CategoryTheory Limits

namespace CategoryTheory.Limits.InitialConstAdjunction

variable {J : Type uJ} [Category.{vJ} J] {C : Type uC} [Category.{vC} C]
  (i : J) (hi : IsInitial i)

/-- Every constant-diagram map is reconstructed by its original initial component. -/
def homEquiv (X : C) (F : J ⥤ C) :
    ((Functor.const J).obj X ⟶ F) ≃ (X ⟶ F.obj i) where
  toFun f := f.app i
  invFun g :=
    { app := fun j => g ≫ F.map (hi.to j)
      naturality := by
        intro j j' p
        change (𝟙 X) ≫ (g ≫ F.map (hi.to j')) = (g ≫ F.map (hi.to j)) ≫ F.map p
        rw [Category.id_comp, Category.assoc, ← F.map_comp]
        congr 2
        exact hi.hom_ext _ _ }
  left_inv f := by
    apply NatTrans.ext
    funext j
    have h := f.naturality (hi.to j)
    change (𝟙 X) ≫ f.app j = f.app i ≫ F.map (hi.to j) at h
    exact h.symm.trans (Category.id_comp _)
  right_inv g := by
    change g ≫ F.map (hi.to i) = g
    rw [hi.hom_ext (hi.to i) (𝟙 i), F.map_id, Category.comp_id]

/-- The actual initial object constructs the whole constant/evaluation adjunction. -/
def adjunction : Functor.const J ⊣ (evaluation J C).obj i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv i hi
      homEquiv_naturality_left_symm := by
        intro X' X F h g
        apply NatTrans.ext
        funext j
        change (h ≫ g) ≫ F.map (hi.to j) = h ≫ (g ≫ F.map (hi.to j))
        exact Category.assoc _ _ _
      homEquiv_naturality_right := by
        intro X F G f p
        rfl }

/-- The adjunction evaluates the actual natural transformation at the original initial object. -/
theorem homEquiv_apply (X : C) (F : J ⥤ C) (f : (Functor.const J).obj X ⟶ F) :
    (homEquiv i hi X F) f = f.app i := rfl

/-- Each reconstructed component uses the same unique original indexing arrow. -/
theorem homEquiv_symm_app (X : C) (F : J ⥤ C) (g : X ⟶ F.obj i) (j : J) :
    ((homEquiv i hi X F).symm g).app j = g ≫ F.map (hi.to j) := rfl

end CategoryTheory.Limits.InitialConstAdjunction
