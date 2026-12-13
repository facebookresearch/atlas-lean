/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Dimension of functor families after essentially surjective precomposition

Precomposing a functor family restricts the objects witnessing its support. An
essentially surjective functor reaches every object up to isomorphism, so each
witness can be recovered on the source. Support, uniform upper bounds and exact
dimension are therefore preserved by essentially surjective precomposition.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uι uA vA uC vC uD vD

namespace CategoryTheory.FunctorFamily

variable {ι : Type uι} {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- Precomposition cannot create a degree with a nonzero value. -/
theorem support_precomp_subset (F : ι → C ⥤ D) (U : A ⥤ C) :
    support (fun i => U ⋙ F i) ⊆ support F := by
  rintro i ⟨X, hX⟩
  exact ⟨U.obj X, hX⟩

/-- A pointwise zero family remains pointwise zero after precomposition. -/
theorem IsZeroFamily.precomp {F : ι → C ⥤ D} (h : IsZeroFamily F) (U : A ⥤ C) :
    IsZeroFamily (fun i => U ⋙ F i) :=
  fun i X => h i (U.obj X)

/-- Every uniform upper bound remains an upper bound after precomposition. -/
theorem VanishesAbove.precomp [LT ι] {F : ι → C ⥤ D} {n : ι}
    (h : VanishesAbove F n) (U : A ⥤ C) : VanishesAbove (fun i => U ⋙ F i) n :=
  fun i hi X => h i hi (U.obj X)

variable (F : ι → C ⥤ D) (U : A ⥤ C) [U.EssSurj]

/-- Essential surjectivity recovers each nonzero witness in the target source
category, hence preserves the support of the functor family. -/
theorem support_precomp : support (fun i => U ⋙ F i) = support F := by
  ext i
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨U.obj X, hX⟩
  · rintro ⟨X, hX⟩
    refine ⟨U.objPreimage X, fun h => hX ?_⟩
    exact ((F i).mapIso (U.objObjPreimageIso X)).isZero_iff.mp h

/-- Essentially surjective precomposition preserves and reflects the
pointwise zero condition for the whole functor family. -/
theorem isZeroFamily_precomp_iff :
    IsZeroFamily (fun i => U ⋙ F i) ↔ IsZeroFamily F := by
  rw [← support_eq_empty_iff, support_precomp F U, support_eq_empty_iff]

/-- Essentially surjective precomposition preserves and reflects every
uniform upper bound. -/
theorem vanishesAbove_precomp_iff [LT ι] (n : ι) :
    VanishesAbove (fun i => U ⋙ F i) n ↔ VanishesAbove F n := by
  constructor
  · intro h i hi X
    exact ((F i).mapIso (U.objObjPreimageIso X)).isZero_iff.mp
      (h i hi (U.objPreimage X))
  · exact fun h => h.precomp U

/-- Essentially surjective precomposition preserves an upper bound together
with a nonzero witness in its top degree. -/
theorem hasDimension_precomp_iff [LT ι] (n : ι) :
    HasDimension (fun i => U ⋙ F i) n ↔ HasDimension F n := by
  unfold HasDimension
  rw [vanishesAbove_precomp_iff F U n, support_precomp F U]

end CategoryTheory.FunctorFamily
