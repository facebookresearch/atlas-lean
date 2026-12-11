/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Retained components of an actual strong transformation

Each new component is compared by a given actual two-isomorphism to
the original component. Conjugating the original naturality maps
retains their complete unit, composition and arbitrary two-cell
boundaries. All laws are derived from the actual transformation.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory
open CategoryTheory.Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {F G : A ⥤ᵖ B} (τ : F ⟶ G)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, c a ≅ τ.app a)

/-- The actual retained-component naturality square is the original square with both full component comparisons. -/
def componentTransportNaturality {a b : A} (f : a ⟶ b) :
    F.map f ≫ c b ≅ c a ≫ G.map f :=
  whiskerLeftIso (F.map f) (κ b) ≪≫ τ.naturality f ≪≫ whiskerRightIso (κ a).symm (G.map f)

/-- Naturality on every possibly noninvertible two-cell follows from the SAME original square and exchange. -/
theorem componentTransport_twoCell {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ c b ≫ (componentTransportNaturality τ c κ g).hom =
      (componentTransportNaturality τ c κ f).hom ≫ c a ◁ G.map₂ η := by
  simp only [componentTransportNaturality, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, τ.naturality_naturality_assoc]
  rw [whisker_exchange]

/-- The actual original identity square gives the complete retained-component unitor equation. -/
theorem componentTransport_identity (a : A) :
    (componentTransportNaturality τ c κ (𝟙 a)).hom ≫ c a ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ c a ≫ (λ_ (c a)).hom ≫ (ρ_ (c a)).inv := by
  simp only [componentTransportNaturality, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, τ.naturality_id_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc]
  rw [← comp_whiskerRight, (κ a).hom_inv_id, id_whiskerRight, Category.comp_id]

end CategoryTheory.Pseudofunctor.StrongTrans
