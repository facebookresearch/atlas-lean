/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Augmentation comparisons in the native homotopy category

Augmented complexes are objects of the native under category of their
actual augmentation source. Applying the native homotopy quotient identifies
two comparisons precisely when their underlying maps are homotopic.

For supplied injective resolutions, native comparison uniqueness and native
extension by zero give the corresponding integer-cochain homotopy. The
comparison remains over the actual resolution coaugmentation.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I : Type w} {c : ComplexShape I}

/-- Two actual augmentation comparisons become the same under-category
morphism after the native homotopy quotient exactly when their underlying
complex maps are homotopic. -/
theorem under_quotient_comparison_eq_iff_homotopy
    {B : HomologicalComplex C c} {J K : Under B} (f g : J ⟶ K) :
    (Under.post (HomotopyCategory.quotient C c)).map f =
        (Under.post (HomotopyCategory.quotient C c)).map g ↔
      Nonempty (Homotopy f.right g.right) := by
  constructor
  · intro h
    have hq : (HomotopyCategory.quotient C c).map f.right =
        (HomotopyCategory.quotient C c).map g.right :=
      congrArg (fun m => m.right) h
    exact ⟨HomotopyCategory.homotopyOfEq f.right g.right hq⟩
  · rintro ⟨h⟩
    apply (Under.forget ((HomotopyCategory.quotient C c).obj B)).map_injective
    exact HomotopyCategory.eq_of_homotopy f.right g.right h

end HomologicalComplex

namespace CategoryTheory.InjectiveResolution.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
  {f : X ⟶ Y}

/-- Native uniqueness for two supplied resolution maps, transported by the
native extension of homotopies to the integer cochain models. -/
def integerComparisonHomotopy (φ ψ : Hom I J f) : Homotopy φ.hom' ψ.hom' :=
  (InjectiveResolution.descHomotopy f φ.hom ψ.hom φ.ι_comp_hom ψ.ι_comp_hom).extend
    ComplexShape.embeddingUpNat

/-- A supplied resolution map gives an actual integer augmentation comparison
over the original resolved-object map. -/
def integerUnderComparison (φ : Hom I J f) :
    Under.mk I.ι' ⟶
      Under.mk ((CochainComplex.singleFunctor C 0).map f ≫ J.ι') :=
  Under.homMk φ.hom' φ.ι'_comp_hom'

/-- The two supplied integer augmentation comparisons have the same image
under the native homotopy quotient. -/
theorem integerUnderComparison_quotient_eq (φ ψ : Hom I J f) :
    (Under.post (HomotopyCategory.quotient C (ComplexShape.up ℤ))).map
        (integerUnderComparison φ) =
      (Under.post (HomotopyCategory.quotient C (ComplexShape.up ℤ))).map
        (integerUnderComparison ψ) := by
  apply (HomologicalComplex.under_quotient_comparison_eq_iff_homotopy _ _).2
  exact ⟨integerComparisonHomotopy φ ψ⟩

end CategoryTheory.InjectiveResolution.Hom
