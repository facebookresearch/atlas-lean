/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.SectionsComparison
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Sections comparisons and the inverse-image unit

When the constant comparison is obtained from the actual composite
adjunction, its sections mate is the unit of the intervening adjunction,
read by the original sections functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uD vD

namespace CategoryTheory.Adjunction

variable {A : Type uA} {C : Type uC} {D : Type uD}
  [Category.{vA} A] [Category.{vC} C] [Category.{vD} D]
  {c₁ : A ⥤ C} {Γ : C ⥤ A} {L : C ⥤ D} {R : D ⥤ C} {c₂ : A ⥤ D}
  (a₁ : c₁ ⊣ Γ) (adj : L ⊣ R) (a₂ : c₂ ⊣ R ⋙ Γ)

/-- The sections mate of the canonical constant comparison is the actual
intervening adjunction unit followed by the sections functor. -/
theorem sectionsComparison_leftAdjointUniq :
    a₁.sectionsComparison a₂ L ((a₁.comp adj).leftAdjointUniq a₂).inv =
      Γ.leftUnitor.inv ≫ whiskerRight adj.unit Γ ≫ (Functor.associator L R Γ).hom := by
  let e := (a₁.comp adj).leftAdjointUniq a₂
  apply Eq.symm
  apply a₁.sectionsComparison_unique a₂ L e.inv
  intro X
  simp only [NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, Category.comp_id]
  change c₂.map (Γ.map (adj.unit.app X)) ≫ a₂.counit.app (L.obj X) =
    e.inv.app (Γ.obj X) ≫ L.map (a₁.counit.app X)
  apply (cancel_epi (e.hom.app (Γ.obj X))).1
  have hn := e.hom.naturality (Γ.map (adj.unit.app X))
  have hc := a₁.counit.naturality (adj.unit.app X)
  simp only [Functor.comp_map, Functor.id_map] at hc
  calc
    _ = L.map (c₁.map (Γ.map (adj.unit.app X))) ≫
        e.hom.app (Γ.obj (R.obj (L.obj X))) ≫ a₂.counit.app (L.obj X) := by
      simpa only [Functor.comp_map, Category.assoc] using
        congrArg (fun k ↦ k ≫ a₂.counit.app (L.obj X)) hn.symm
    _ = L.map (c₁.map (Γ.map (adj.unit.app X))) ≫ (a₁.comp adj).counit.app
        (L.obj X) := by
      rw [Adjunction.leftAdjointUniq_hom_counit_app]
    _ = L.map (c₁.map (Γ.map (adj.unit.app X))) ≫
        L.map (a₁.counit.app (R.obj (L.obj X))) ≫ adj.counit.app (L.obj X) := by
      rw [Adjunction.comp_counit_app]
    _ = L.map (c₁.map (Γ.map (adj.unit.app X)) ≫
        a₁.counit.app (R.obj (L.obj X))) ≫ adj.counit.app (L.obj X) := by
      rw [← Category.assoc, ← L.map_comp]
    _ = L.map (a₁.counit.app X ≫ adj.unit.app X) ≫ adj.counit.app (L.obj X) := by
      rw [hc]
    _ = L.map (a₁.counit.app X) ≫
        (L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X)) := by
      rw [L.map_comp, Category.assoc]
    _ = L.map (a₁.counit.app X) := by
      rw [adj.left_triangle_components, Category.comp_id]
    _ = _ := by
      rw [← Category.assoc, e.hom_inv_id_app, Category.id_comp]

end CategoryTheory.Adjunction
