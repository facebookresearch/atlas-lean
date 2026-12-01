/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Endpoint arrows of reindexed nerve simplices

A simplex map reindexes a chain of composable arrows. The unique order arrow
from zero to its new zeroth index gives the corresponding arrow of the chain.
These endpoint arrows preserve identities and compose with reindexing. Faces
and degeneracies are the corresponding special cases.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe v u

namespace CategoryTheory.nerve

variable {C : Type u} [Category.{v} C]

/-- The endpoint arrow from a chain's first object to the first object after a simplex map. -/
def mapLeftHom {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') (F : (nerve C).obj Δ) :
    F.left ⟶ ((nerve C).map f F).left :=
  F.map (homOfLE (Fin.zero_le
    ((SimplexCategory.toCat.map f.unop).toFunctor.obj (0 : Fin (Δ'.unop.len + 1)))))

/-- The identity simplex map gives the identity endpoint arrow. -/
@[simp]
theorem mapLeftHom_id (Δ : SimplexCategoryᵒᵖ) (F : (nerve C).obj Δ) :
    mapLeftHom (𝟙 Δ) F = 𝟙 F.left := by
  change F.map (homOfLE (Fin.zero_le (0 : Fin (Δ.unop.len + 1)))) = 𝟙 F.left
  rw [show homOfLE (Fin.zero_le (0 : Fin (Δ.unop.len + 1))) = 𝟙 0 from
    Subsingleton.elim _ _, F.map_id]
  rfl

/-- Endpoint arrows compose with the nerve reindexing of composable chains. -/
theorem mapLeftHom_comp {Δ₁ Δ₂ Δ₃ : SimplexCategoryᵒᵖ}
    (f : Δ₁ ⟶ Δ₂) (g : Δ₂ ⟶ Δ₃) (F : (nerve C).obj Δ₁) :
    mapLeftHom f F ≫ mapLeftHom g ((nerve C).map f F) = mapLeftHom (f ≫ g) F := by
  let Gf : Fin (Δ₂.unop.len + 1) ⥤ Fin (Δ₁.unop.len + 1) :=
    (SimplexCategory.toCat.map f.unop).toFunctor
  let Gg : Fin (Δ₃.unop.len + 1) ⥤ Fin (Δ₂.unop.len + 1) :=
    (SimplexCategory.toCat.map g.unop).toFunctor
  change F.map (homOfLE (Fin.zero_le (Gf.obj 0))) ≫
    F.map (Gf.map (homOfLE (Fin.zero_le (Gg.obj 0)))) =
      F.map (homOfLE (Fin.zero_le (Gf.obj (Gg.obj 0))))
  rw [← F.map_comp]
  congr 1
  exact Subsingleton.elim _ _

/-- The zeroth face changes the left endpoint to the old second object. -/
theorem face_left_zero {n : ℕ} (F : ComposableArrows C (n + 1)) :
    ((nerve C).δ (0 : Fin (n + 2)) F).left = F.obj' 1 := rfl

/-- A nonzero face preserves the left endpoint. -/
theorem face_left_eq_of_ne_zero {n : ℕ} {i : Fin (n + 2)}
    (hi : i.val ≠ 0) (F : ComposableArrows C (n + 1)) :
    F.left = ((nerve C).δ i F).left := by
  have hi0 : i ≠ 0 := by
    intro h
    apply hi
    rw [h]
    rfl
  change F.obj ⟨0, by omega⟩ = ((nerve C).δ i F).obj (0 : Fin _)
  rw [CategoryTheory.nerve.δ_obj]
  congr 1
  exact (Fin.succAbove_ne_zero_zero hi0).symm

/-- Canonical arrow from the old left endpoint to the left endpoint after a face. It is the image
under the chain functor of the unique order arrow from zero to the new zeroth index. -/
abbrev faceLeftHom {n : ℕ} (i : Fin (n + 2))
    (F : ComposableArrows C (n + 1)) :
    F.left ⟶ ((nerve C).δ i F).left :=
  mapLeftHom (SimplexCategory.δ i).op F

/-- The endpoint arrow for the first face is the first arrow of the given composable-arrow chain. -/
@[simp]
theorem faceLeftHom_zero {n : ℕ} (F : ComposableArrows C (n + 1)) :
    faceLeftHom (0 : Fin (n + 2)) F = F.map' 0 1 := rfl

/-- Degeneracies preserve the left endpoint. -/
theorem degeneracy_left_eq {n : ℕ} {i : Fin (n + 1)}
    (F : ComposableArrows C n) :
    F.left = ((nerve C).σ i F).left := by
  change F.obj ⟨0, by omega⟩ = ((nerve C).σ i F).obj (0 : Fin _)
  rw [CategoryTheory.nerve.σ_obj]
  have h : (⟨0, by omega⟩ : Fin _) = i.predAbove (0 : Fin _) :=
    Fin.predAbove_right_zero.symm
  exact congrArg _ h

/-- Canonical arrow from the old left endpoint to the left endpoint after a degeneracy. -/
abbrev degeneracyLeftHom {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    F.left ⟶ ((nerve C).σ i F).left :=
  mapLeftHom (SimplexCategory.σ i).op F

end CategoryTheory.nerve
