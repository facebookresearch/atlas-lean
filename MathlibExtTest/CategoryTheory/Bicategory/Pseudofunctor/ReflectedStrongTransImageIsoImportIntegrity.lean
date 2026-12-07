/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransImageIso

/-!
# Literal image isomorphisms of reflected strong transformations

These examples use the ordinary category of strong transformations and
modifications. The three bicategories have independent universes. The
chosen source components and their given image isomorphisms are arbitrary;
both modification directions keep these exact component maps. Naturality
is checked at arbitrary one-cells, identities, and composites, with the
original compositor caps visible in the whiskered transformation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace CategoryTheory.Pseudofunctor.ReflectedStrongTransImageIsoImportIntegrity

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB uC vC wC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} (Q : B ⥤ᵖ C)
  (hQ : ∀ a b, (Q.toPrelaxFunctor.mapFunctor a b).FullyFaithful)
  (τ : F.comp Q ⟶ G.comp Q)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, Q.map (c a) ≅ τ.app a)

example : pfWhiskerRight (reflectStrong Q hQ τ c κ) Q ≅ τ :=
  reflectedStrongImageIso Q hQ τ c κ

example : pfWhiskerRight (reflectStrong Q hQ τ c κ) Q ⟶ τ :=
  (reflectedStrongImageIso Q hQ τ c κ).hom

example : τ ⟶ pfWhiskerRight (reflectStrong Q hQ τ c κ) Q :=
  (reflectedStrongImageIso Q hQ τ c κ).inv

example : StrongTrans.Modification (pfWhiskerRight (reflectStrong Q hQ τ c κ) Q) τ :=
  (reflectedStrongImageIso Q hQ τ c κ).hom.as

example : StrongTrans.Modification τ (pfWhiskerRight (reflectStrong Q hQ τ c κ) Q) :=
  (reflectedStrongImageIso Q hQ τ c κ).inv.as

example (a : A) :
    (pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).app a = Q.map (c a) := rfl

example (a : A) :
    (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a = (κ a).hom :=
  reflectedStrongImageIso_hom_app Q hQ τ c κ a

example (a : A) :
    (reflectedStrongImageIso Q hQ τ c κ).inv.as.app a = (κ a).inv :=
  reflectedStrongImageIso_inv_app Q hQ τ c κ a

example (a : A) :
    (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a ≫
      (reflectedStrongImageIso Q hQ τ c κ).inv.as.app a = 𝟙 (Q.map (c a)) :=
  (κ a).hom_inv_id

example (a : A) :
    (reflectedStrongImageIso Q hQ τ c κ).inv.as.app a ≫
      (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a = 𝟙 (τ.app a) :=
  (κ a).inv_hom_id

example :
    (reflectedStrongImageIso Q hQ τ c κ).hom ≫
      (reflectedStrongImageIso Q hQ τ c κ).inv =
        𝟙 (pfWhiskerRight (reflectStrong Q hQ τ c κ) Q) :=
  (reflectedStrongImageIso Q hQ τ c κ).hom_inv_id

example :
    (reflectedStrongImageIso Q hQ τ c κ).inv ≫
      (reflectedStrongImageIso Q hQ τ c κ).hom = 𝟙 τ :=
  (reflectedStrongImageIso Q hQ τ c κ).inv_hom_id

example {a b : A} (f : a ⟶ b) :
    (pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality f =
      reflectedPostcompNaturality Q hQ τ c κ f := rfl

example {a b : A} (f : a ⟶ b) :
    (pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality f =
      (Q.mapComp (F.map f) (c b)).symm ≪≫
        Q.map₂Iso (reflectedNaturality Q hQ τ c κ f) ≪≫ Q.mapComp (c a) (G.map f) := rfl

example {a b : A} (f : a ⟶ b) :
    (pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality f =
      (reflectionImage Q τ c κ).naturality f :=
  reflectedPostcompNaturality_readback Q hQ τ c κ f

example {a b : A} (f : a ⟶ b) :
    (F.comp Q).map f ◁ (reflectedStrongImageIso Q hQ τ c κ).hom.as.app b ≫
        (τ.naturality f).hom =
      ((pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality f).hom ≫
        (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a ▷ (G.comp Q).map f :=
  reflectedStrongImageIso_naturality Q hQ τ c κ f

example {a b : A} (f : a ⟶ b) :
    Q.map (F.map f) ◁ (κ b).hom ≫ (τ.naturality f).hom =
      (reflectedPostcompNaturality Q hQ τ c κ f).hom ≫ (κ a).hom ▷ Q.map (G.map f) :=
  reflectedStrongImageIso_naturality Q hQ τ c κ f

example {a b : A} (f : a ⟶ b) :
    (F.comp Q).map f ◁ (reflectedStrongImageIso Q hQ τ c κ).inv.as.app b ≫
        ((pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality f).hom =
      (τ.naturality f).hom ≫
        (reflectedStrongImageIso Q hQ τ c κ).inv.as.app a ▷ (G.comp Q).map f :=
  (reflectedStrongImageIso Q hQ τ c κ).inv.as.naturality f

example {a b : A} (f : a ⟶ b) :
    Q.map (F.map f) ◁ (κ b).inv ≫ (reflectedPostcompNaturality Q hQ τ c κ f).hom =
      (τ.naturality f).hom ≫ (κ a).inv ▷ Q.map (G.map f) :=
  (reflectedStrongImageIso Q hQ τ c κ).inv.as.naturality f

example (a : A) :
    (F.comp Q).map (𝟙 a) ◁ (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a ≫
        (τ.naturality (𝟙 a)).hom =
      ((pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality (𝟙 a)).hom ≫
        (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a ▷ (G.comp Q).map (𝟙 a) :=
  reflectedStrongImageIso_naturality Q hQ τ c κ (𝟙 a)

example {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    (F.comp Q).map (f ≫ g) ◁ (reflectedStrongImageIso Q hQ τ c κ).hom.as.app d ≫
        (τ.naturality (f ≫ g)).hom =
      ((pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality (f ≫ g)).hom ≫
        (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a ▷ (G.comp Q).map (f ≫ g) :=
  reflectedStrongImageIso_naturality Q hQ τ c κ (f ≫ g)

#print axioms CategoryTheory.Pseudofunctor.reflectedStrongImageIso
#print axioms CategoryTheory.Pseudofunctor.reflectedStrongImageIso_hom_app
#print axioms CategoryTheory.Pseudofunctor.reflectedStrongImageIso_inv_app
#print axioms CategoryTheory.Pseudofunctor.reflectedStrongImageIso_naturality

end CategoryTheory.Pseudofunctor.ReflectedStrongTransImageIsoImportIntegrity

end
