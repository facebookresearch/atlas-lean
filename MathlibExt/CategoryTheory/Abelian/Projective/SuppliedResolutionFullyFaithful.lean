/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionModels
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomEquiv

/-!
# Full faithfulness of the original supplied projective models

An actual morphism of model complexes descends to the original object
map. Native homotopy comparison identifies its homotopy-category class
with the original model-functor map. Native homotopies also prove that
this descended map is independent of the representative.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every actual model morphism is the map of its earned original base morphism. -/
theorem suppliedModels_map_chainBase (P : ∀ X : C, ProjectiveResolution X)
    {X Y : C} (u : (P X).complex ⟶ (P Y).complex) :
    (suppliedModels P).map (chainBaseMap (P X) (P Y) u) =
      (HomotopyCategory.quotient C _).map u :=
  suppliedModels_map_of_hom P (homOfChainMap (P X) (P Y) u)

/-- The original supplied model functor is full, without a supplied inverse on morphisms. -/
theorem suppliedModels_full (P : ∀ X : C, ProjectiveResolution X) :
    Functor.Full (suppliedModels P) where
  map_surjective {X Y} α := by
    exact (resolutionHomEquiv (P X) (P Y)).surjective α

/-- The original supplied model functor is faithful by the native homotopy-generated base map. -/
theorem suppliedModels_faithful (P : ∀ X : C, ProjectiveResolution X) :
    Functor.Faithful (suppliedModels P) where
  map_injective {X Y} f g h := by
    exact (resolutionHomEquiv (P X) (P Y)).injective h

/-- The actual original model functor is additive by the native homotopy comparison of sums. -/
theorem suppliedModels_additive (P : ∀ X : C, ProjectiveResolution X) :
    (suppliedModels P).Additive where
  map_add {X Y} {f g} := resolutionHomEquiv_add (P X) (P Y) f g

end CategoryTheory.ProjectiveResolution
