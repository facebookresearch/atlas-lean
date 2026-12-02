/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomSuspensionGenerators
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentVertices

/-!
# Diagonal and reverse Homs of a suspension

For a simplicial set K, the free two-object suspension has only identity paths on each diagonal
and no path from right to left. Its diagonal Hom simplicial sets are tensor units, and its
reverse Hom is empty.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.CoherentRealization.HomSuspensionUnits
open SimplicialQuiver HomSuspensionGenerators
variable (K : SSet.{u})

/-- There is no path from right to left in the suspension quiver. -/
theorem no_reverse {n : SimplexCategoryᵒᵖ}
    (p : SimplicialQuiver.Path (quiver K) n right left) : False :=
  left_ne_right (path_to_left K p).symm

/-- Every path with source right has target right. -/
theorem path_from_right {n : SimplexCategoryᵒᵖ} {a : Objects.{u}}
    (p : SimplicialQuiver.Path (quiver K) n right a) : a = right := by
  let _ : Quiver Objects.{u} := quiverAt (quiver K) n
  induction p with
  | nil => rfl
  | @cons b c p a ih =>
    subst b
    exact False.elim (no_generator_from_right K a)

/-- Every path from right to right is the empty identity path. -/
theorem path_right_right {n : SimplexCategoryᵒᵖ}
    (p : SimplicialQuiver.Path (quiver K) n right right) :
    p = @Quiver.Path.nil Objects.{u} (quiverAt (quiver K) n) right := by
  let _ : Quiver Objects.{u} := quiverAt (quiver K) n
  cases p with
  | nil => rfl
  | @cons b c p a =>
    have hb := path_from_right K p
    subst b
    exact False.elim (no_generator_from_right K a)

/-- The left diagonal Hom of the free suspension is isomorphic to the simplicial tensor unit. -/
def leftUnitIso : 𝟙_ SSet.{u} ≅ freeHom (quiver K) left left where
  hom := freeId (quiver K) left
  inv := CartesianMonoidalCategory.toUnit _
  hom_inv_id := by ext n p; rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    exact (path_left_left K p).symm

/-- The right diagonal Hom of the free suspension is isomorphic to the simplicial tensor unit. -/
def rightUnitIso : 𝟙_ SSet.{u} ≅ freeHom (quiver K) right right where
  hom := freeId (quiver K) right
  inv := CartesianMonoidalCategory.toUnit _
  hom_inv_id := by ext n p; rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    exact (path_right_right K p).symm

/-- The reverse Hom from right to left in the free suspension is isomorphic to the empty simplicial
set.
-/
def reverseEmptyIso : freeHom (quiver K) right left ≅ empty.{u} where
  hom := {
    app n := ↾fun p => False.elim (no_reverse K p)
    naturality n m f := by ext p; exact False.elim (no_reverse K p) }
  inv := {
    app n := ↾fun p => p.elim
    naturality n m f := by ext p; exact p.elim }
  hom_inv_id := by ext n p; exact False.elim (no_reverse K p)
  inv_hom_id := by ext n p; exact p.elim

end CategoryTheory.CoherentRealization.HomSuspensionUnits
