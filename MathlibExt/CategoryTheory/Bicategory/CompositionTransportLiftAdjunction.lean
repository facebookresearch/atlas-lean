/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportAdjunction

/-!
# The same source adjunction under coherent composition choices

The lift to a chosen bicategory and the canonical comparison to another
choice use the same original objects and Hom maps. Their compositors
cancel on both unit and counit. Thus the actual adjunction lifted from
the original bicategory is retained by the canonical choice comparison.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w uC vC

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.CompositionTransport

private theorem cancel_unit {C : Type uC} [Category.{vC} C] {a b c d : C}
    (η : a ⟶ b) (k : b ≅ c) (l : b ≅ d) :
    (η ≫ k.hom) ≫ (k.inv ≫ l.hom) = η ≫ l.hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem cancel_counit {C : Type uC} [Category.{vC} C] {a b c d : C}
    (ε : b ⟶ a) (k : b ≅ c) (l : b ≅ d) :
    (l.inv ≫ k.hom) ≫ (k.inv ≫ ε) = l.inv ≫ ε := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable {B : Type u} [Bicategory.{w, v} B]

/-- The lifted adjunction retains its exact original unit followed by the selected binary comparison. -/
theorem lift_mapAdjunction_unit (d : Data (B := B)) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    ((lift d).mapAdjunction adj).unit = adj.unit ≫ (d.comparison a b a).hom.app (f, g) :=
  Category.id_comp _

/-- The corresponding counit is preceded by the inverse selected comparison and is otherwise unchanged. -/
theorem lift_mapAdjunction_counit (d : Data (B := B)) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    ((lift d).mapAdjunction adj).counit = (d.comparison b a b).inv.app (g, f) ≫ adj.counit :=
  congrArg (fun k => (d.comparison b a b).inv.app (g, f) ≫ k) (Category.comp_id adj.counit)

/-- The canonical composition-choice comparison retains the entire adjunction lifted from the same original source. -/
theorem changeAdjunction_lift (d e : Data (B := B)) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    changeAdjunction d e ((lift d).mapAdjunction adj) = (lift e).mapAdjunction adj := by
  apply Bicategory.Adjunction.ext
  · rw [changeAdjunction_unit, lift_mapAdjunction_unit, lift_mapAdjunction_unit]
    change (adj.unit ≫ (d.comparison a b a).hom.app (f, g)) ≫
      ((d.comparison a b a).inv.app (f, g) ≫ (e.comparison a b a).hom.app (f, g)) =
      adj.unit ≫ (e.comparison a b a).hom.app (f, g)
    exact cancel_unit adj.unit ((d.comparison a b a).app (f, g)) ((e.comparison a b a).app (f, g))
  · rw [changeAdjunction_counit, lift_mapAdjunction_counit, lift_mapAdjunction_counit]
    change ((e.comparison b a b).inv.app (g, f) ≫ (d.comparison b a b).hom.app (g, f)) ≫
      ((d.comparison b a b).inv.app (g, f) ≫ adj.counit) =
      (e.comparison b a b).inv.app (g, f) ≫ adj.counit
    exact cancel_counit adj.counit ((d.comparison b a b).app (g, f)) ((e.comparison b a b).app (g, f))

end CategoryTheory.Bicategory.CompositionTransport
