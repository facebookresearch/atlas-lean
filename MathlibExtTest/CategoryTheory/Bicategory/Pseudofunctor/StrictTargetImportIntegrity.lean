/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrictTargetBicategory

/-!
# Ordinary imported clients of the native strict-target pseudofunctor bicategory

The source bicategory is arbitrary. The source and target retain all six independent
universe levels, and objects remain full weak pseudofunctors. Whole modifications and
chosen coherence isomorphisms are compared, not only their object components.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans.Tests.StrictTargetImportIntegrity

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]
  {F G : X ⥤ᵖ Y}

example {η υ : F ⟶ G} (Γ : η ⟶ υ)
    (hApp : ∀ a, η.app a = υ.app a)
    (hΓ : ∀ a, Γ.as.app a = eqToHom (hApp a)) : η = υ :=
  eq_of_modification_eqToHom Γ hApp hΓ

example {η υ : F ⟶ G} (I : η ≅ υ)
    (hApp : ∀ a, η.app a = υ.app a)
    (hI : ∀ a, I.hom.as.app a = eqToHom (hApp a)) :
    ∃ h : η = υ, I = eqToIso h :=
  iso_eqToIso_of_components I hApp hI

variable [Bicategory.Strict Y]

example : Bicategory.Strict (X ⥤ᵖ Y) := strictTargetBicategory

example : Bicategory.Strict (X ⥤ᵖ Y) := inferInstance

example (η : F ⟶ G) :
    ∃ h : 𝟙 F ≫ η = η, (λ_ η) = eqToIso h :=
  leftUnitor_equalityTransport η

example (η : F ⟶ G) :
    ∃ h : η ≫ 𝟙 G = η, (ρ_ η) = eqToIso h :=
  rightUnitor_equalityTransport η

example {H J : X ⥤ᵖ Y} (η : F ⟶ G) (υ : G ⟶ H) (ω : H ⟶ J) :
    ∃ h : (η ≫ υ) ≫ ω = η ≫ υ ≫ ω, (α_ η υ ω) = eqToIso h :=
  associator_equalityTransport η υ ω

example (η : F ⟶ G) : 𝟙 F ≫ η = η :=
  (inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).id_comp η

example (η : F ⟶ G) : η ≫ 𝟙 G = η :=
  (inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).comp_id η

example {H J : X ⥤ᵖ Y} (η : F ⟶ G) (υ : G ⟶ H) (ω : H ⟶ J) :
    (η ≫ υ) ≫ ω = η ≫ υ ≫ ω :=
  (inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).assoc η υ ω

example (η : F ⟶ G) :
    (λ_ η) = eqToIso ((inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).id_comp η) :=
  (inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).leftUnitor_eqToIso η

example (η : F ⟶ G) :
    (ρ_ η) = eqToIso ((inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).comp_id η) :=
  (inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).rightUnitor_eqToIso η

example {H J : X ⥤ᵖ Y} (η : F ⟶ G) (υ : G ⟶ H) (ω : H ⟶ J) :
    (α_ η υ ω) = eqToIso ((inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).assoc η υ ω) :=
  (inferInstance : Bicategory.Strict (X ⥤ᵖ Y)).associator_eqToIso η υ ω

example {η υ : F ⟶ G} (p : η = υ) (a : X) (hp : η.app a = υ.app a) :
    (eqToHom p : η ⟶ υ).as.app a = eqToHom hp :=
  eqToHom_as_app' p a hp

end CategoryTheory.Pseudofunctor.StrongTrans.Tests.StrictTargetImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.eq_of_modification_eqToHom
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.iso_eqToIso_of_components
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.leftUnitor_equalityTransport
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.rightUnitor_equalityTransport
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.associator_equalityTransport
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.strictTargetBicategory
