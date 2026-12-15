/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Dimension of functor families after faithful postcomposition

A functor preserving zero morphisms carries a zero object to a zero object. If it is
faithful, the converse follows by reflecting the equality between the identity and the
zero endomorphism. Consequently postcomposition with such a functor preserves support,
uniform upper bounds, and exact dimension of an indexed family of functors.
-/

@[expose] public section

open CategoryTheory.Limits

universe uι uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]

/-- A faithful functor preserving zero morphisms detects zero objects by reflecting
the equality `𝟙 X = 0`. -/
theorem isZero_obj_iff_of_faithful (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [G.Faithful] (X : D) : IsZero (G.obj X) ↔ IsZero X := by
  constructor
  · intro h
    apply (IsZero.iff_id_eq_zero X).mpr
    exact G.zero_of_map_zero (𝟙 X) (by
      simpa only [Functor.map_id] using (IsZero.iff_id_eq_zero (G.obj X)).mp h)
  · exact G.map_isZero

end CategoryTheory.Functor

namespace CategoryTheory.FunctorFamily

variable {ι : Type uι} {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]

/-- Postcomposition with a functor preserving zero morphisms cannot create a new
degree in the support. -/
theorem support_comp_subset (F : ι → C ⥤ D) (G : D ⥤ E)
    [G.PreservesZeroMorphisms] : support (fun i => F i ⋙ G) ⊆ support F := by
  intro i hi
  obtain ⟨X, hX⟩ := hi
  exact ⟨X, fun h => hX (G.map_isZero h)⟩

/-- A pointwise zero family remains pointwise zero after postcomposition with a
functor preserving zero morphisms. -/
theorem IsZeroFamily.comp {F : ι → C ⥤ D} (h : IsZeroFamily F) (G : D ⥤ E)
    [G.PreservesZeroMorphisms] : IsZeroFamily (fun i => F i ⋙ G) :=
  fun i X => G.map_isZero (h i X)

/-- Every upper bound for a functor family remains an upper bound after
postcomposition with a functor preserving zero morphisms. -/
theorem VanishesAbove.comp [LT ι] {F : ι → C ⥤ D} {n : ι}
    (h : VanishesAbove F n) (G : D ⥤ E) [G.PreservesZeroMorphisms] :
    VanishesAbove (fun i => F i ⋙ G) n :=
  fun i hi X => G.map_isZero (h i hi X)

variable (F : ι → C ⥤ D) (G : D ⥤ E) [G.PreservesZeroMorphisms] [G.Faithful]

/-- A faithful functor preserving zero morphisms preserves the support of an
indexed functor family. -/
theorem support_comp : support (fun i => F i ⋙ G) = support F := by
  ext i
  change (∃ X : C, ¬ IsZero (G.obj ((F i).obj X))) ↔
    ∃ X : C, ¬ IsZero ((F i).obj X)
  simp only [G.isZero_obj_iff_of_faithful]

/-- Faithful postcomposition preserves and reflects the pointwise zero condition
for the whole functor family. -/
theorem isZeroFamily_comp_iff :
    IsZeroFamily (fun i => F i ⋙ G) ↔ IsZeroFamily F := by
  simp only [IsZeroFamily, Functor.comp_obj, G.isZero_obj_iff_of_faithful]

/-- Faithful postcomposition preserves and reflects each uniform upper bound. -/
theorem vanishesAbove_comp_iff [LT ι] (n : ι) :
    VanishesAbove (fun i => F i ⋙ G) n ↔ VanishesAbove F n := by
  simp only [VanishesAbove, Functor.comp_obj, G.isZero_obj_iff_of_faithful]

/-- Faithful postcomposition preserves both an upper bound and a nonzero witness
in its top degree, hence preserves exact dimension. -/
theorem hasDimension_comp_iff [LT ι] (n : ι) :
    HasDimension (fun i => F i ⋙ G) n ↔ HasDimension F n := by
  unfold HasDimension
  rw [vanishesAbove_comp_iff F G n, support_comp F G]

end CategoryTheory.FunctorFamily
