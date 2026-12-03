/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Transport of an enriched Hom family through actual isomorphisms

The identities and compositions are conjugated through the Hom-object Isos.
Both unit laws and the whole associativity equation follow from the original
enrichment, tensor functoriality and associator naturality. Comparison maps
between two transported families preserve identities and composition and
satisfy the identity and cocycle equations.

This is a transport lemma. The derived application constructs the Hom Isos
from original replacement maps and weak localization; it does not take a
desired derived Hom Iso as an input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Enriched.HomFamilyTransport

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  {C : Type uC} [hC : EnrichedCategory V C]
  (H : C → C → V) (θ : ∀ X Y, H X Y ≅ (X ⟶[V] Y))

/-- The transported identity is the original identity followed by the inverse Hom Iso. -/
def identity (X : C) : 𝟙_ V ⟶ H X X := eId V X ≫ (θ X X).inv

/-- The transported full composition retains the original composition and both input Hom Isos. -/
def composition (X Y Z : C) : H X Y ⊗ H Y Z ⟶ H X Z :=
  ((θ X Y).hom ⊗ₘ (θ Y Z).hom) ≫ eComp V X Y Z ≫ (θ X Z).inv

/-- The original identity is recovered on the complete Hom object. -/
@[reassoc]
theorem identity_hom (X : C) : identity H θ X ≫ (θ X X).hom = eId V X := by
  simp only [identity, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The original full composition is recovered after the output Hom comparison. -/
@[reassoc]
theorem composition_hom (X Y Z : C) :
    composition H θ X Y Z ≫ (θ X Z).hom =
      ((θ X Y).hom ⊗ₘ (θ Y Z).hom) ≫ eComp V X Y Z := by
  simp only [composition, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem identity_tensor (X Y : C) :
    (identity H θ X ▷ H X Y) ≫ ((θ X X).hom ⊗ₘ (θ X Y).hom) =
      eId V X ⊗ₘ (θ X Y).hom := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, identity_hom, Category.id_comp]

private theorem tensor_identity (X Y : C) :
    (H X Y ◁ identity H θ Y) ≫ ((θ X Y).hom ⊗ₘ (θ Y Y).hom) =
      (θ X Y).hom ⊗ₘ eId V Y := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, identity_hom]

/-- The original left unit law proves the transported left unit law. -/
theorem identity_comp (X Y : C) :
    (λ_ (H X Y)).inv ≫ identity H θ X ▷ H X Y ≫ composition H θ X X Y =
      𝟙 (H X Y) := by
  apply (cancel_mono (θ X Y).hom).mp
  simp only [Category.assoc, composition_hom, Category.id_comp]
  rw [← Category.assoc (identity H θ X ▷ H X Y)
    ((θ X X).hom ⊗ₘ (θ X Y).hom) (eComp V X X Y), identity_tensor,
    leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]

/-- The original right unit law proves the transported right unit law. -/
theorem comp_identity (X Y : C) :
    (ρ_ (H X Y)).inv ≫ H X Y ◁ identity H θ Y ≫ composition H θ X Y Y =
      𝟙 (H X Y) := by
  apply (cancel_mono (θ X Y).hom).mp
  simp only [Category.assoc, composition_hom, Category.id_comp]
  rw [← Category.assoc (H X Y ◁ identity H θ Y)
    ((θ X Y).hom ⊗ₘ (θ Y Y).hom) (eComp V X Y Y), tensor_identity,
    rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]

/-- Tensoring a transported first composition retains all three input Hom Isos. -/
@[reassoc]
theorem composition_whiskerRight (W X Y Z : C) :
    (composition H θ W X Y ▷ H Y Z) ≫ ((θ W Y).hom ⊗ₘ (θ Y Z).hom) =
      (((θ W X).hom ⊗ₘ (θ X Y).hom) ⊗ₘ (θ Y Z).hom) ≫
        eComp V W X Y ▷ (Y ⟶[V] Z) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, composition_hom,
    Category.id_comp, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- Tensoring a transported second composition retains all three input Hom Isos. -/
@[reassoc]
theorem composition_whiskerLeft (W X Y Z : C) :
    (H W X ◁ composition H θ X Y Z) ≫ ((θ W X).hom ⊗ₘ (θ X Z).hom) =
      ((θ W X).hom ⊗ₘ ((θ X Y).hom ⊗ₘ (θ Y Z).hom)) ≫
        (W ⟶[V] X) ◁ eComp V X Y Z := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, composition_hom,
    Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- Associator naturality and the original full associativity prove transported associativity. -/
theorem composition_assoc (W X Y Z : C) :
    (α_ (H W X) (H X Y) (H Y Z)).inv ≫
        composition H θ W X Y ▷ H Y Z ≫ composition H θ W Y Z =
      H W X ◁ composition H θ X Y Z ≫ composition H θ W X Z := by
  apply (cancel_mono (θ W Z).hom).mp
  simp only [Category.assoc, composition_hom]
  rw [composition_whiskerRight_assoc, composition_whiskerLeft_assoc,
    ← associator_inv_naturality_assoc, e_assoc]

/-- The entire enriched category is constructed from the original enrichment and Hom Isos. -/
@[instance_reducible]
def transport : EnrichedCategory V C where
  Hom := H
  id := identity H θ
  comp := composition H θ
  id_comp := identity_comp H θ
  comp_id := comp_identity H θ
  assoc := composition_assoc H θ

variable (H' H'' : C → C → V)
  (θ' : ∀ X Y, H' X Y ≅ (X ⟶[V] Y))
  (θ'' : ∀ X Y, H'' X Y ≅ (X ⟶[V] Y))

/-- The comparison between two transported full Hom families. -/
def comparison (X Y : C) : H X Y ⟶ H' X Y := (θ X Y).hom ≫ (θ' X Y).inv

/-- Full comparison preserves the transported identity. -/
theorem comparison_identity (X : C) :
    identity H θ X ≫ comparison H θ H' θ' X X = identity H' θ' X := by
  apply (cancel_mono (θ' X X).hom).mp
  simp only [comparison, Category.assoc, Iso.inv_hom_id, Category.comp_id, identity_hom]

/-- Full comparison preserves the transported tensor of Hom objects and composition. -/
theorem comparison_composition (X Y Z : C) :
    composition H θ X Y Z ≫ comparison H θ H' θ' X Z =
      (comparison H θ H' θ' X Y ⊗ₘ comparison H θ H' θ' Y Z) ≫
        composition H' θ' X Y Z := by
  apply (cancel_mono (θ' X Z).hom).mp
  simp only [comparison, Category.assoc, Iso.inv_hom_id, Category.comp_id, composition_hom]
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Comparison is an enriched functor between the two constructed enrichments. -/
def comparisonFunctor :
    @EnrichedFunctor V _ _ C (@transport V _ _ C hC H θ)
      C (@transport V _ _ C hC H' θ') :=
  @EnrichedFunctor.mk V _ _ C (@transport V _ _ C hC H θ)
    C (@transport V _ _ C hC H' θ') (fun X => X)
    (fun X Y => @comparison V _ _ C hC H θ H' θ' X Y)
    (@comparison_identity V _ _ C hC H θ H' θ')
    (@comparison_composition V _ _ C hC H θ H' θ')

/-- The full Hom comparison of a family with itself is the identity. -/
theorem comparison_id (X Y : C) : comparison H θ H θ X Y = 𝟙 (H X Y) := by
  simp only [comparison, Iso.hom_inv_id]

/-- The full Hom comparisons satisfy the cocycle equation for all three choices. -/
theorem comparison_comp (X Y : C) :
    comparison H θ H' θ' X Y ≫ comparison H' θ' H'' θ'' X Y =
      comparison H θ H'' θ'' X Y := by
  simp only [comparison, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Enriched.HomFamilyTransport
