/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.SignedCoderivationFunctor

/-!
# Comparison and reflection of signed coderivations

The component of a monoidal natural isomorphism identifies the actual
image counit and coproduct with isomorphism transport. Additivity on
the receiving functor is inherited through the native natural
isomorphism API. Faithful strong monoidal functors also reflect the
signed coderivation equations: cancellation uses their invertible
unit and tensor comparisons.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.SignedCoderivation

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D]

/-- Conjugation through two successive isomorphisms agrees with successive transport. -/
theorem conjugate_trans {X Y Z : C} (e : X ≅ Y) (f : Y ≅ Z) (d : X ⟶ X) :
    conjugate (e ≪≫ f) d = conjugate f (conjugate e d) := by
  simp only [conjugate, Iso.homCongr_apply, Iso.trans_hom, Iso.trans_inv, Category.assoc]

/-- Transport along an identity isomorphism preserves the endomorphism. -/
@[simp] theorem conjugate_refl {X : C} (d : X ⟶ X) : conjugate (Iso.refl X) d = d := by
  simp only [conjugate, Iso.homCongr_apply, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id]

/-- Transport back through the inverse recovers the original endomorphism. -/
@[simp] theorem conjugate_symm {X Y : C} (e : X ≅ Y) (d : X ⟶ X) :
    conjugate e.symm (conjugate e d) = d := by
  simp only [conjugate, Iso.homCongr_apply, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    e.hom_inv_id_assoc, e.hom_inv_id, Category.comp_id]

/-- A functor commutes with conjugation using its native image isomorphism. -/
theorem map_conjugate (F : C ⥤ D) {X Y : C} (e : X ≅ Y) (d : X ⟶ X) :
    F.map (conjugate e d) = conjugate (F.mapIso e) (F.map d) := by
  simp only [conjugate, Iso.homCongr_apply, F.map_comp, Functor.mapIso_hom, Functor.mapIso_inv]

/-- Boundary naturality is preserved when both source and target are transported. -/
theorem conjugate_naturality {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (dX : X ⟶ X) (dY : Y ⟶ Y) (f : X ⟶ Y) (h : dX ≫ f = f ≫ dY) :
    conjugate e dX ≫ (e.inv ≫ f ≫ e'.hom) =
      (e.inv ≫ f ≫ e'.hom) ≫ conjugate e' dY := by
  simp only [conjugate, Iso.homCongr_apply, Category.assoc,
    e.hom_inv_id_assoc, e'.hom_inv_id_assoc]
  rw [← Category.assoc dX f, h]
  simp only [Category.assoc]

section NaturalComparison

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
  (e : F ≅ G) [NatTrans.IsMonoidal e.hom]

/-- The receiving counit is the original image counit transported by the component iso. -/
theorem natIso_counit_eq {X : C} (ε : X ⟶ 𝟙_ C) :
    G.map ε ≫ η G = (e.app X).inv ≫ F.map ε ≫ η F := by
  apply (cancel_epi (e.app X).hom).mp
  rw [natIso_counit]
  simp only [← Category.assoc, (e.app X).hom_inv_id, Category.id_comp]

/-- The receiving coproduct is the original image coproduct transported by the component iso. -/
theorem natIso_comul_eq {X : C} (Δ : X ⟶ X ⊗ X) :
    G.map Δ ≫ δ G X X =
      (e.app X).inv ≫ F.map Δ ≫ δ F X X ≫ ((e.app X).hom ⊗ₘ (e.app X).hom) := by
  apply (cancel_epi (e.app X).hom).mp
  rw [natIso_comul]
  simp only [← Category.assoc, (e.app X).hom_inv_id, Category.id_comp]

/-- A component comparison transfers square-zero without a separate receiving-side assumption. -/
theorem natIso_square {X : C} (d : X ⟶ X) (h : F.map d ≫ F.map d = 0) :
    G.map d ≫ G.map d = 0 := by
  rw [← natIso_conjugate e d]
  exact conjugate_square (e.app X) _ h

/-- A component comparison transfers the parity involution. -/
theorem natIso_involution {X : C} (γ : X ⟶ X)
    (h : F.map γ ≫ F.map γ = 𝟙 (F.obj X)) :
    G.map γ ≫ G.map γ = 𝟙 (G.obj X) := by
  rw [← natIso_conjugate e γ]
  exact conjugate_involution (e.app X) _ h

/-- A component comparison transfers anticommutation of the image boundary and parity. -/
theorem natIso_odd {X : C} (γ d : X ⟶ X)
    (h : F.map γ ≫ F.map d = -(F.map d ≫ F.map γ)) :
    G.map γ ≫ G.map d = -(G.map d ≫ G.map γ) := by
  rw [← natIso_conjugate e γ, ← natIso_conjugate e d]
  exact conjugate_odd (e.app X) _ _ h

/-- The receiving boundary annihilates its actual receiving counit. -/
theorem natIso_boundary_counit {X : C} (d : X ⟶ X) (ε : X ⟶ 𝟙_ C)
    (h : F.map d ≫ (F.map ε ≫ η F) = 0) :
    G.map d ≫ (G.map ε ≫ η G) = 0 := by
  rw [← natIso_conjugate e d, natIso_counit_eq e ε]
  exact conjugate_counit (e.app X) _ _ h

/-- The receiving boundary satisfies the actual receiving coproduct equation. -/
theorem natIso_boundary_comul {X : C} (γ d : X ⟶ X) (Δ : X ⟶ X ⊗ X)
    (h : F.map d ≫ (F.map Δ ≫ δ F X X) =
      (F.map Δ ≫ δ F X X) ≫ tensorEnd (F.map γ) (F.map d)) :
    G.map d ≫ (G.map Δ ≫ δ G X X) =
      (G.map Δ ≫ δ G X X) ≫ tensorEnd (G.map γ) (G.map d) := by
  rw [← natIso_conjugate e γ, ← natIso_conjugate e d, natIso_comul_eq e Δ]
  simpa only [Category.assoc] using conjugate_comul (e.app X) _ _ _ h

end NaturalComparison

section NativeTransport

variable {F G : C ⥤ D} [F.Monoidal] [F.Additive] (e : F ≅ G)

/-- Native functor and monoidal transport preserve square-zero on the receiving image. -/
theorem transported_square {X : C} (d : X ⟶ X) (h : d ≫ d = 0) :
    G.map d ≫ G.map d = 0 := by
  letI : G.Additive := Functor.additive_of_iso e
  exact map_square G d h

/-- The native transported functor retains oddness without an extra additive assumption. -/
theorem transported_odd {X : C} (γ d : X ⟶ X) (h : γ ≫ d = -(d ≫ γ)) :
    G.map γ ≫ G.map d = -(G.map d ≫ G.map γ) := by
  letI : G.Additive := Functor.additive_of_iso e
  exact map_odd G γ d h

/-- Native monoidal transport preserves annihilation of the transported image counit. -/
theorem transported_counit {X : C} (d : X ⟶ X) (ε : X ⟶ 𝟙_ C) (h : d ≫ ε = 0) :
    letI : G.Monoidal := Functor.Monoidal.transport e
    G.map d ≫ (G.map ε ≫ η G) = 0 := by
  letI : G.Monoidal := Functor.Monoidal.transport e
  letI : G.Additive := Functor.additive_of_iso e
  exact map_counit G d ε h

/-- Native monoidal transport preserves the signed coderivation equation. -/
theorem transported_comul {X : C} (γ d : X ⟶ X) (Δ : X ⟶ X ⊗ X)
    (h : d ≫ Δ = Δ ≫ tensorEnd γ d) :
    letI : G.Monoidal := Functor.Monoidal.transport e
    G.map d ≫ (G.map Δ ≫ δ G X X) =
      (G.map Δ ≫ δ G X X) ≫ tensorEnd (G.map γ) (G.map d) := by
  letI : G.Monoidal := Functor.Monoidal.transport e
  letI : G.Additive := Functor.additive_of_iso e
  exact map_comul G γ d Δ h

end NativeTransport

section FaithfulReflection

variable (F : C ⥤ D) [F.Additive] [F.Faithful]

/-- A faithful additive functor reflects the square-zero equation. -/
theorem map_square_iff {X : C} (d : X ⟶ X) :
    F.map d ≫ F.map d = 0 ↔ d ≫ d = 0 := by
  constructor
  · intro h
    apply F.map_injective
    simpa only [F.map_comp, F.map_zero] using h
  · exact map_square F d

/-- A faithful functor reflects the parity involution. -/
theorem map_involution_iff {X : C} (γ : X ⟶ X) :
    F.map γ ≫ F.map γ = 𝟙 (F.obj X) ↔ γ ≫ γ = 𝟙 X := by
  constructor
  · intro h
    apply F.map_injective
    simpa only [F.map_comp, F.map_id] using h
  · exact map_involution F γ

/-- A faithful additive functor reflects the exterior oddness equation. -/
theorem map_odd_iff {X : C} (γ d : X ⟶ X) :
    F.map γ ≫ F.map d = -(F.map d ≫ F.map γ) ↔ γ ≫ d = -(d ≫ γ) := by
  constructor
  · intro h
    apply F.map_injective
    simpa only [F.map_comp, F.map_neg] using h
  · exact map_odd F γ d

variable [F.Monoidal]

/-- An invertible unit comparison lets a faithful functor reflect zero counit. -/
theorem map_counit_iff {X : C} (d : X ⟶ X) (ε : X ⟶ 𝟙_ C) :
    F.map d ≫ (F.map ε ≫ η F) = 0 ↔ d ≫ ε = 0 := by
  constructor
  · intro h
    apply F.map_injective
    apply (cancel_mono (η F)).mp
    simpa only [F.map_comp, F.map_zero, Category.assoc, zero_comp] using h
  · exact map_counit F d ε

/-- An invertible tensor comparison lets a faithful functor reflect the coderivation equation. -/
theorem map_comul_iff {X : C} (γ d : X ⟶ X) (Δ : X ⟶ X ⊗ X) :
    F.map d ≫ (F.map Δ ≫ δ F X X) =
        (F.map Δ ≫ δ F X X) ≫ tensorEnd (F.map γ) (F.map d) ↔
      d ≫ Δ = Δ ≫ tensorEnd γ d := by
  constructor
  · intro h
    apply F.map_injective
    apply (cancel_mono (δ F X X)).mp
    simpa only [F.map_comp, Category.assoc, map_tensorEnd] using h
  · exact map_comul F γ d Δ

end FaithfulReflection

end CategoryTheory.SignedCoderivation
