/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrictSections

/-! Direct full native clients with independent source and fixed-factor universes. -/

open CategoryTheory CategoryTheory.Bicategory Category

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

section Left

variable [Bicategory.Strict B]

example (b : B) : StrictPseudofunctor A (A × B) := Bicategory.Prod.sectLStrict b

example (b : B) :
    (Bicategory.Prod.sectLStrict (A := A) b).toStrictlyUnitaryPseudofunctor =
      Bicategory.Prod.sectL A b := rfl

example (b : B) {a₀ a₁ a₂ : A} (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) :
    (Bicategory.Prod.sectL A b).map (f ≫ g) =
      (Bicategory.Prod.sectL A b).map f ≫ (Bicategory.Prod.sectL A b).map g :=
  Bicategory.Prod.sectL_map_comp b f g

example (b : B) {a₀ a₁ a₂ : A} (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) :
    (Bicategory.Prod.sectL A b).mapComp f g =
      eqToIso (Bicategory.Prod.sectL_map_comp b f g) :=
  Bicategory.Prod.sectL_mapComp_eq b f g

end Left

section Right

variable [Bicategory.Strict A]

example (a : A) : StrictPseudofunctor B (A × B) := Bicategory.Prod.sectRStrict a

example (a : A) :
    (Bicategory.Prod.sectRStrict (B := B) a).toStrictlyUnitaryPseudofunctor =
      Bicategory.Prod.sectR a B := rfl

example (a : A) {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    (Bicategory.Prod.sectR a B).map (f ≫ g) =
      (Bicategory.Prod.sectR a B).map f ≫ (Bicategory.Prod.sectR a B).map g :=
  Bicategory.Prod.sectR_map_comp a f g

example (a : A) {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    (Bicategory.Prod.sectR a B).mapComp f g =
      eqToIso (Bicategory.Prod.sectR_map_comp a f g) :=
  Bicategory.Prod.sectR_mapComp_eq a f g

end Right
