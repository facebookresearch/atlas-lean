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
  let u : X ⟶ R.obj (L.obj X) := adj.unit.app X
  let c : c₁.obj (Γ.obj X) ⟶ X := a₁.counit.app X
  have hn : L.map (c₁.map (Γ.map u)) ≫ e.hom.app (Γ.obj (R.obj (L.obj X))) =
      e.hom.app (Γ.obj X) ≫ c₂.map (Γ.map u) := by
    simpa only [Functor.comp_map] using e.hom.naturality (Γ.map u)
  have hc : c₁.map (Γ.map u) ≫ a₁.counit.app (R.obj (L.obj X)) = c ≫ u := by
    simpa only [Functor.comp_map, Functor.id_map] using a₁.counit.naturality u
  have he : e.hom.app (Γ.obj (R.obj (L.obj X))) ≫ a₂.counit.app (L.obj X) =
      (a₁.comp adj).counit.app (L.obj X) :=
    Adjunction.leftAdjointUniq_hom_app_counit (a₁.comp adj) a₂ (L.obj X)
  have ht : L.map u ≫ adj.counit.app (L.obj X) = 𝟙 (L.obj X) :=
    adj.left_triangle_components X
  change c₂.map (Γ.map u) ≫ a₂.counit.app (L.obj X) =
    e.inv.app (Γ.obj X) ≫ L.map c
  apply (cancel_epi (e.hom.app (Γ.obj X))).1
  exact (CategoryTheory.Category.assoc (obj := D) (e.hom.app (Γ.obj X))
    (c₂.map (Γ.map u)) (a₂.counit.app (L.obj X))).symm.trans
      ((congrArg (fun k => k ≫ a₂.counit.app (L.obj X)) hn).symm.trans
        ((CategoryTheory.Category.assoc (obj := D) (L.map (c₁.map (Γ.map u)))
          (e.hom.app (Γ.obj (R.obj (L.obj X)))) (a₂.counit.app (L.obj X))).trans
            ((congrArg (fun k => L.map (c₁.map (Γ.map u)) ≫ k) he).trans
              (by
                rw [Adjunction.comp_counit_app]
                have hm := congrArg L.map hc
                simp only [Functor.map_comp] at hm
                exact (CategoryTheory.Category.assoc (obj := D)
                  (L.map (c₁.map (Γ.map u)))
                  (L.map (a₁.counit.app (R.obj (L.obj X))))
                  (adj.counit.app (L.obj X))).symm.trans
                    ((congrArg (fun k => k ≫ adj.counit.app (L.obj X)) hm).trans
                      ((CategoryTheory.Category.assoc (obj := D) (L.map c) (L.map u)
                        (adj.counit.app (L.obj X))).trans
                          ((congrArg (fun k => L.map c ≫ k) ht).trans
                            ((Category.comp_id (L.map c)).trans
                              ((Category.id_comp (L.map c)).symm.trans
                                ((congrArg (fun k => k ≫ L.map c)
                                  (e.hom_inv_id_app (Γ.obj X))).symm.trans
                                    (CategoryTheory.Category.assoc (obj := D)
                                      (e.hom.app (Γ.obj X)) (e.inv.app (Γ.obj X))
                                      (L.map c))))))))))))

end CategoryTheory.Adjunction
