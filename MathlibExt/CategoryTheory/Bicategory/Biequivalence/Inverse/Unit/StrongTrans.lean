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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit.Naturality
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit.Identity
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit.Composition

/-!
# The chosen inverse unit strong transformation

The chosen point cells and naturality isomorphisms assemble into the forward
strong transformation from the source composite to the identity pseudofunctor.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The complete chosen unit comparison from `F.comp G` to the identity
pseudofunctor. -/
noncomputable def inverseUnitStrongTrans
    (hF : F.IsBiequivalence) :
    StrongTrans (F.comp (inversePseudofunctor hF)) (Pseudofunctor.id B) where
  app b := (unitPointEquivalence hF b).hom
  naturality f := unitNaturalityIso hF f
  naturality_naturality eta := unitNaturalityIso_naturality hF eta
  naturality_id b := unitNaturalityIso_identity hF b
  naturality_comp f g := unitNaturalityIso_comp hF f g

@[simp]
theorem inverseUnitStrongTrans_app
    (hF : F.IsBiequivalence) (b : B) :
    (inverseUnitStrongTrans hF).app b =
      (unitPointEquivalence hF b).hom := rfl

@[simp]
theorem inverseUnitStrongTrans_naturality
    (hF : F.IsBiequivalence) {b₀ b₁ : B} (f : b₀ ⟶ b₁) :
    (inverseUnitStrongTrans hF).naturality f =
      unitNaturalityIso hF f := rfl

end CategoryTheory.Pseudofunctor.IsBiequivalence
