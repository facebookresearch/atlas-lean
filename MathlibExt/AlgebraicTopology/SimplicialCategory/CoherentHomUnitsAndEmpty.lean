/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentVertices

/-!
# Diagonal and reversed interval path nerves

In a linear order, a path with identical endpoints is the singleton path, so its nerve is the
simplicial tensor unit. Existence of any path simplex from a to b implies a ≤ b. If a ≤ b fails,
the path nerve is empty and has a unique map to every simplicial set.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomUnitsAndEmpty
open SimplicialEnrichment
variable {J : Type u} [LinearOrder J]

/-- Any two paths with the same endpoint a are equal. -/
theorem diagonalPath_unique (a : J) (p q : SimplicialThickening.Path a a) : p = q := by
  apply SimplicialThickening.Path.ext
  ext x
  constructor
  · intro hx
    have h : x = a := le_antisymm (p.le_right x hx) (p.left_le x hx)
    simpa only [h] using q.left
  · intro hx
    have h : x = a := le_antisymm (q.le_right x hx) (q.left_le x hx)
    simpa only [h] using p.left

private instance (a : J) (p q : SimplicialThickening.Path a a) : Subsingleton (p ⟶ q) where
  allEq f g := by
    apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

/-- In every simplicial degree, the diagonal path nerve has a unique simplex. -/
theorem diagonalSimplex_unique (a : J) (q : SimplexCategoryᵒᵖ)
    (p r : (nerve (SimplicialThickening.Path a a)).obj q) : p = r :=
  CategoryTheory.Functor.ext (fun _ => diagonalPath_unique a _ _) (fun _ _ _ =>
    Subsingleton.elim _ _)

/-- The nerve of paths from a to a is isomorphic to the simplicial tensor unit. -/
def unitIso (a : J) : 𝟙_ SSet.{u} ≅ nerve (SimplicialThickening.Path a a) where
  hom := eId SSet.{u} (SimplicialThickening.mk a)
  inv := CartesianMonoidalCategory.toUnit _
  hom_inv_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    exact diagonalSimplex_unique a q _ _

/-- The enriched identity map to the diagonal path nerve is an isomorphism. -/
theorem unit_isIso (a : J) : IsIso (eId SSet.{u} (SimplicialThickening.mk a)) :=
  (unitIso a).isIso_hom

/-- Existence of a simplex in the path nerve from a to b implies a ≤ b. -/
theorem source_order {a b : J} {q : SimplexCategoryᵒᵖ}
    (p : (nerve (SimplicialThickening.Path a b)).obj q) : a ≤ b := (p.obj 0).le

/-- If a ≤ b fails, define the unique map from the (a, b)-path nerve to Y. -/
def emptyMap {a b : J} (h : ¬a ≤ b) (Y : SSet.{u}) : nerve (SimplicialThickening.Path a b) ⟶ Y where
  app q := ↾fun p => False.elim (h (source_order p))
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact False.elim (h (source_order p))

/-- If a ≤ b fails, any two maps from the (a, b)-path nerve to Y are equal. -/
theorem empty_hom_ext {a b : J} (h : ¬a ≤ b) {Y : SSet.{u}}
    (f g : nerve (SimplicialThickening.Path a b) ⟶ Y) : f = g := by
  apply SSet.hom_ext
  intro q
  apply ConcreteCategory.hom_ext
  intro p
  exact False.elim (h (source_order p))

end CategoryTheory.CoherentRealization.HomUnitsAndEmpty
