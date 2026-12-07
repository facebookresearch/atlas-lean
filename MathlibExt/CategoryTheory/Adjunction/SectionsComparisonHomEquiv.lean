/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.SectionsComparison

/-!
# Sections comparisons on adjoint transposes

The sections comparison induced by a map of constant functors carries
the transpose of a coefficient morphism to the transpose of its pullback.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uD vD

namespace CategoryTheory.Adjunction

variable {A : Type uA} {C : Type uC} {D : Type uD}
  [Category.{vA} A] [Category.{vC} C] [Category.{vD} D]
  {c₁ : A ⥤ C} {Γ₁ : C ⥤ A} {c₂ : A ⥤ D} {Γ₂ : D ⥤ A}
  (a₁ : c₁ ⊣ Γ₁) (a₂ : c₂ ⊣ Γ₂) (L : C ⥤ D)

/-- The actual sections comparison carries an adjoint transpose to the
transpose of the raw constant map followed by the coefficient pullback. -/
theorem sectionsComparison_homEquiv (e : c₂ ⟶ c₁ ⋙ L)
    {M : A} {X : C} (f : c₁.obj M ⟶ X) :
    a₂.homEquiv M (L.obj X) (e.app M ≫ L.map f) =
      a₁.homEquiv M X f ≫ (a₁.sectionsComparison a₂ L e).app X := by
  let β := a₁.sectionsComparison a₂ L e
  calc
    _ = a₂.unit.app M ≫ Γ₂.map (e.app M) ≫ Γ₂.map (L.map f) := by
      rw [Adjunction.homEquiv_apply, Γ₂.map_comp]
    _ = a₁.unit.app M ≫ β.app (c₁.obj M) ≫ Γ₂.map (L.map f) := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ k ≫ Γ₂.map (L.map f)) (a₁.sectionsComparison_unit a₂ L e M).symm
    _ = a₁.unit.app M ≫ Γ₁.map f ≫ β.app X := by
      simpa only [Category.assoc, Functor.comp_map] using
        congrArg (fun k ↦ a₁.unit.app M ≫ k) (β.naturality f).symm
    _ = _ := by
      rw [Adjunction.homEquiv_apply, Category.assoc]

end CategoryTheory.Adjunction
