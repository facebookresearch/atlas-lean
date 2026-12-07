/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityModificationComponents
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransTransportComponents

/-!
# Existing whole modifications with identity components

An actual whole Iso whose components are the identity after a proved
whole-transformation equality is that equality Iso. The naturality data
are already part of the given whole modification; this is its equality
characteristic, not pointwise promotion of a family.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {F G : A ⥤ᵖ B}

/-- An already constructed whole Iso with the actual identity components is the proved
equality Iso. -/
theorem iso_eq_eqToIso {η θ : F ⟶ G} (h : η = θ) (e : η ≅ θ)
    (he : ∀ a, HEq (e.hom.as.app a) (𝟙 (η.app a))) : e = eqToIso h := by
  cases h
  apply Iso.ext
  ext a
  exact eq_of_heq (he a)

/-- The same actual whole Iso has identity inverse components as well. -/
theorem iso_inv_component {η θ : F ⟶ G} (h : η = θ) (e : η ≅ θ)
    (he : ∀ a, HEq (e.hom.as.app a) (𝟙 (η.app a))) (a : A) :
    HEq (e.inv.as.app a) (𝟙 (η.app a)) := by
  rw [iso_eq_eqToIso h e he]
  exact eqToIso_inv_app_heq h a

end CategoryTheory.Pseudofunctor.StrongTrans
