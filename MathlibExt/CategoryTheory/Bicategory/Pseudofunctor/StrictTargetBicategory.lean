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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-! # The full weak-pseudofunctor bicategory with a strict target -/

@[expose] public section

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y] {F G : X ⥤ᵖ Y}

/-- A complete modification with equality components identifies both whole transformations. -/
theorem eq_of_modification_eqToHom {η υ : F ⟶ G} (Γ : η ⟶ υ)
    (hApp : ∀ a, η.app a = υ.app a)
    (hΓ : ∀ a, Γ.as.app a = eqToHom (hApp a)) : η = υ := by
  have hApps : η.app = υ.app := funext hApp
  obtain ⟨app₀, nat₀, _, _, _⟩ := η
  obtain ⟨app₁, nat₁, _, _, _⟩ := υ
  dsimp only at hApps hApp hΓ ⊢
  cases hApps
  apply StrongTrans.ext
  · intro a
    rfl
  · intro a b f
    have hn := Γ.as.naturality f
    have h₀ : Γ.as.app a = 𝟙 (app₀ a) := hΓ a
    have h₁ : Γ.as.app b = 𝟙 (app₀ b) := hΓ b
    rw [h₀, h₁, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, Category.comp_id] at hn
    exact heq_of_eq (Iso.ext hn.symm)

/-- The entire chosen Iso is its equality transport when every original component is so. -/
theorem iso_eqToIso_of_components {η υ : F ⟶ G} (I : η ≅ υ)
    (hApp : ∀ a, η.app a = υ.app a)
    (hI : ∀ a, I.hom.as.app a = eqToHom (hApp a)) :
    ∃ h : η = υ, I = eqToIso h := by
  let h := eq_of_modification_eqToHom I.hom hApp hI
  refine ⟨h, Iso.ext ?_⟩
  apply StrongTrans.homCategory.ext
  intro a
  change I.hom.as.app a = (eqToHom h).as.app a
  rw [StrongTrans.eqToHom_as_app' h a (hApp a)]
  exact hI a

variable [Bicategory.Strict Y]

/-- The original left unitor on full weak pseudofunctors retains its whole equality Iso. -/
theorem leftUnitor_equalityTransport (η : F ⟶ G) :
    ∃ h : 𝟙 F ≫ η = η, (λ_ η) = eqToIso h := by
  apply iso_eqToIso_of_components (λ_ η)
    (fun a => Bicategory.Strict.id_comp (η.app a))
  intro a
  change (λ_ (η.app a)).hom = eqToHom (Bicategory.Strict.id_comp (η.app a))
  exact congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso (η.app a))

/-- The original right unitor retains every full weak-pseudofunctor object and component. -/
theorem rightUnitor_equalityTransport (η : F ⟶ G) :
    ∃ h : η ≫ 𝟙 G = η, (ρ_ η) = eqToIso h := by
  apply iso_eqToIso_of_components (ρ_ η)
    (fun a => Bicategory.Strict.comp_id (η.app a))
  intro a
  change (ρ_ (η.app a)).hom = eqToHom (Bicategory.Strict.comp_id (η.app a))
  exact congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso (η.app a))

/-- The full original associator retains the same complete source transformations and Isos. -/
theorem associator_equalityTransport {H J : X ⥤ᵖ Y}
    (η : F ⟶ G) (υ : G ⟶ H) (ω : H ⟶ J) :
    ∃ h : (η ≫ υ) ≫ ω = η ≫ υ ≫ ω, (α_ η υ ω) = eqToIso h := by
  apply iso_eqToIso_of_components (α_ η υ ω)
    (fun a => Bicategory.Strict.assoc (η.app a) (υ.app a) (ω.app a))
  intro a
  change (α_ (η.app a) (υ.app a) (ω.app a)).hom =
    eqToHom (Bicategory.Strict.assoc (η.app a) (υ.app a) (ω.app a))
  exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso (η.app a) (υ.app a) (ω.app a))

/-- Strictness of the existing full weak-pseudofunctor bicategory comes from the target alone. -/
scoped instance strictTargetBicategory : Bicategory.Strict (X ⥤ᵖ Y) where
  id_comp η := Classical.choose (leftUnitor_equalityTransport η)
  comp_id η := Classical.choose (rightUnitor_equalityTransport η)
  assoc η υ ω := Classical.choose (associator_equalityTransport η υ ω)
  leftUnitor_eqToIso η := Classical.choose_spec (leftUnitor_equalityTransport η)
  rightUnitor_eqToIso η := Classical.choose_spec (rightUnitor_equalityTransport η)
  associator_eqToIso η υ ω := Classical.choose_spec (associator_equalityTransport η υ ω)

end CategoryTheory.Pseudofunctor.StrongTrans
