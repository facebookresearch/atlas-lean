/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCategoryAdjunction
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Equivalence

/-!
# Hom maps of enriched isomorphisms

An isomorphism of small simplicial categories induces an isomorphism between the Hom simplicial sets
at every pair of source objects. The same holds for an enriched functor that is an isomorphism in
the category of small simplicial categories.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment

/-- For an isomorphism `e : C ≅ D` of simplicial categories and objects `x,y` of `C`, the Hom map
`e.hom.map x y` is an isomorphism of simplicial sets. -/
theorem iso_hom_isIso {C D : Carrier.{u}} (e : C ≅ D) (x y : C) : IsIso (e.hom.map
  x y) := by
  have hq (q : SimplexCategoryᵒᵖ) : IsIso ((e.hom.map x y).app q) := by
    let E := Cat.equivOfIso ((ScalarCategoryAdjunction.scalar q).mapIso e)
    have h := E.fullyFaithfulFunctor.map_bijective (⟨x⟩ : SSet.ScalarObject C q)
      (⟨y⟩ : SSet.ScalarObject C q)
    exact (isIso_iff_bijective _).mpr h
  let _ : ∀ q, IsIso ((e.hom.map x y).app q) := hq
  exact NatIso.isIso_of_isIso_app _

/-- For an invertible enriched functor `F : C ⟶ D` and objects `x,y` of `C`, the Hom map `F.map x
y` is an isomorphism of simplicial sets. -/
theorem map_hom_isIso_of_isIso {C D : Carrier.{u}} (F : C ⟶ D) [IsIso F] (x y : C) : IsIso
  (F.map x y) :=
  iso_hom_isIso (asIso F) x y

end CategoryTheory.SimplicialEnrichment
