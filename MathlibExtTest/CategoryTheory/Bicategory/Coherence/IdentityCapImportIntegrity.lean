/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Coherence.Cap
import MathlibExt.CategoryTheory.Bicategory.Coherence.IdentityCaps
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IdentityCapPasting
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IdentityCapTensorPoint
import MathlibExtTest.CategoryTheory.Bicategory.Coherence.CapTests
import MathlibExt.CategoryTheory.Bicategory.Adjunction.IdentityCaps
import MathlibExt.CategoryTheory.Bicategory.IdentityNormalizationComparison
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
import MathlibExt.CategoryTheory.Bicategory.NormalizedIdentityTriangleComparisons

/-!
# Complete identity-cap calculations as an ordinary importing client

The complete neutral cap test is imported. These additional clients preserve
arbitrary noninvertible cap morphisms, independently chosen isomorphism caps,
weak pseudofunctor identity/composition comparisons, and complete point Isos.
The ambient bicategories and their universe levels remain independent.
-/

noncomputable section

namespace CategoryTheory.Bicategory.Tests.IdentityCapImportIntegrity

open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wE vE uE wA vA uA wB vB uB wC vC uC wD vD uD

section CapMorphisms

variable {E : Type uE} [Bicategory.{wE, vE} E]

-- These two contracts require arbitrary cap morphisms, with no IsIso premise.
example {x : E} {z r : x ⟶ x} (k : z ⟶ 𝟙 x) (kr : r ⟶ 𝟙 x) :
    (z ◁ kr) ≫ (ρ_ z).hom ≫ k = (k ▷ r) ≫ (λ_ r).hom ≫ kr :=
  k5Cap_order k kr

example {x : E} (p q r : x ⟶ x)
    (cp : p ⟶ 𝟙 x) (cq : q ⟶ 𝟙 x) (cr : r ⟶ 𝟙 x) :
    (α_ p q r).hom ≫ (cp ▷ (q ≫ r)) ≫ (λ_ (q ≫ r)).hom ≫
      (cq ▷ r) ≫ (λ_ r).hom ≫ cr =
      (((cp ▷ q) ≫ (λ_ q).hom ≫ cq) ▷ r) ≫ (λ_ r).hom ≫ cr :=
  cap_associator_hom p q r cp cq cr

-- The actual provider's composite cap retains the selected forward/inverse data.
example {x : E} {p q : x ⟶ x} (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (compIdentityCap c d).hom = c.hom ▷ q ≫ (λ_ q).hom ≫ d.hom := rfl

example {x : E} {p q : x ⟶ x} (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (compIdentityCap c d).inv = d.inv ≫ (λ_ q).inv ≫ c.inv ▷ q := by
  simp only [compIdentityCap, Iso.trans_inv, whiskerRightIso_inv, Category.assoc]

example {x : E} {p q : x ⟶ x} (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (X : p ≅ q) :
    X = NormalizedIdentityTriangles.comparison c d ↔ X ≪≫ d = c :=
  IdentityCaps.eq_comparison_iff c d X

example {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    NormalizedIdentityTriangles.comparison c c = Iso.refl p :=
  IdentityCaps.comparison_self c

example {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) :
    NormalizedIdentityTriangles.comparison c d ≪≫
      NormalizedIdentityTriangles.comparison d e =
      NormalizedIdentityTriangles.comparison c e :=
  IdentityCaps.comparison_trans c d e

example {x : E} {p p' q q' : x ⟶ x}
    (c : p ≅ 𝟙 x) (c' : p' ≅ 𝟙 x) (d : q ≅ 𝟙 x) (d' : q' ≅ 𝟙 x) :
    whiskerRightIso (NormalizedIdentityTriangles.comparison c c') q ≪≫
      whiskerLeftIso p' (NormalizedIdentityTriangles.comparison d d') =
      NormalizedIdentityTriangles.comparison (compIdentityCap c d)
        (compIdentityCap c' d') :=
  IdentityCaps.horizontal_comparison c c' d d'

-- A full point can cross distinct vertices; its middle cap is the given value.
example {x y z : E} (p : x ⟶ y) (q : y ⟶ z)
    (g : y ⟶ y) (h : z ⟶ z) (k : g ≅ 𝟙 y) :
    (p ≫ q) ≫ h ≅ (p ≫ g) ≫ (q ≫ h) :=
  IdentityCaps.precompositionPoint p q g h k

example {x : E} {p q g h : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (k : g ≅ 𝟙 x) (l : h ≅ 𝟙 x) :
    IdentityCaps.precompositionPoint p q g h k =
      NormalizedIdentityTriangles.comparison (compIdentityCap (compIdentityCap c d) l)
        (compIdentityCap (compIdentityCap c k) (compIdentityCap d l)) :=
  IdentityCaps.precompositionPoint_eq_comparison c d k l

end CapMorphisms

section WeakPseudofunctors

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

-- Weak mapId data remains explicit on both sides of every mapped cap.
example (F : A ⥤ᵖ B) {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    (mapIdentityCap F c).hom = F.map₂ c.hom ≫ (F.mapId x).hom :=
  mapIdentityCap_hom F c

example (F : A ⥤ᵖ B) {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    (mapIdentityCap F c).inv = (F.mapId x).inv ≫ F.map₂ c.inv :=
  mapIdentityCap_inv F c

example (F : A ⥤ᵖ B) (x : A) :
    mapIdentityCap F (Iso.refl (𝟙 x)) = F.mapId x :=
  mapIdentityCap_refl F x

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    mapIdentityCap (F.comp G) c = mapIdentityCap G (mapIdentityCap F c) :=
  comp_mapIdentityCap F G c

example (F : A ⥤ᵖ B) {x : A} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    F.mapComp p q = NormalizedIdentityTriangles.comparison
      (mapIdentityCap F (compIdentityCap c d))
      (compIdentityCap (mapIdentityCap F c) (mapIdentityCap F d)) :=
  mapComp_identityCap_comparison F c d

example {F G : A ⥤ᵖ B} (eta : F ⟶ G) {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    eta.naturality p =
      whiskerRightIso (mapIdentityCap F c) (eta.app x) ≪≫ λ_ (eta.app x) ≪≫
        (ρ_ (eta.app x)).symm ≪≫
          (whiskerLeftIso (eta.app x) (mapIdentityCap G c)).symm :=
  StrongTrans.naturality_identityCap eta c

-- The complete mapped point uses an actual weak compositor across three vertices.
example (Q : B ⥤ᵖ C) {x y z : B} (p : x ⟶ y) (q : y ⟶ z) :
    𝟙 (Q.obj x) ≫ Q.map (p ≫ q) ≅
      (𝟙 (Q.obj x) ≫ Q.map p) ≫ (𝟙 (Q.obj y) ≫ Q.map q) :=
  postcompositionIdentityCapPoint Q p q

example (Q : B ⥤ᵖ C) {x : B} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (postcompositionIdentityCapPoint Q p q).symm =
      NormalizedIdentityTriangles.comparison
        (compIdentityCap (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q c))
          (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q d)))
        (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q (compIdentityCap c d))) :=
  postcompositionIdentityCapPoint_symm_eq_comparison Q c d

example (H : C ⥤ᵖ D) {x : D} {a b c : C}
    (r : x ⟶ H.obj a) (q : a ⟶ b) (p : b ⟶ c) :
    r ≫ H.map (q ≫ p) ≅ (r ≫ H.map q) ≫ H.map p :=
  compositionAssociatorIdentityCapPoint H r q p

example (H : C ⥤ᵖ D) {a : C} {q p : a ⟶ a} {r : H.obj a ⟶ H.obj a}
    (c : r ≅ 𝟙 (H.obj a)) (d : q ≅ 𝟙 a) (e : p ≅ 𝟙 a) :
    compositionAssociatorIdentityCapPoint H r q p =
      NormalizedIdentityTriangles.comparison
        (compIdentityCap c (mapIdentityCap H (compIdentityCap d e)))
        (compIdentityCap (compIdentityCap c (mapIdentityCap H d)) (mapIdentityCap H e)) :=
  compositionAssociatorIdentityCapPoint_eq_comparison H c d e

end WeakPseudofunctors

end CategoryTheory.Bicategory.Tests.IdentityCapImportIntegrity

namespace CategoryTheory.Bicategory.Tests.IdentityCapImportIntegrity.CanonicalReuse

open CategoryTheory Bicategory
open scoped Bicategory

universe w v u

variable {E : Type u} [Bicategory.{w, v} E]

-- The ordinary canonical provider and the module-mode cap provider use the same full Iso.
example {x : E} {p q : x ⟶ x} (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    NormalizedIdentityTriangles.collapse c d = compIdentityCap c d := rfl

-- Both whiskers keep all three independently chosen caps at fresh universe levels.
example {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) :
    whiskerRightIso (NormalizedIdentityTriangles.comparison c d) r =
      NormalizedIdentityTriangles.comparison (compIdentityCap c e) (compIdentityCap d e) :=
  IdentityCaps.whiskerRight_comparison c d e

example {x : E} {p q r : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (e : r ≅ 𝟙 x) :
    whiskerLeftIso p (NormalizedIdentityTriangles.comparison d e) =
      NormalizedIdentityTriangles.comparison (compIdentityCap c d) (compIdentityCap c e) :=
  IdentityCaps.whiskerLeft_comparison c d e

-- The complete canonical compatibility equation retains the original composite cap API.
example {x : E} {p p' q q' : x ⟶ x}
    (c : p ≅ 𝟙 x) (c' : p' ≅ 𝟙 x) (d : q ≅ 𝟙 x) (d' : q' ≅ 𝟙 x) :
    (whiskerRightIso (NormalizedIdentityTriangles.comparison c c') q ≪≫
      whiskerLeftIso p' (NormalizedIdentityTriangles.comparison d d')) ≪≫
      compIdentityCap c' d' = compIdentityCap c d :=
  NormalizedIdentityTriangles.collapse_comparison c d c' d'

end CategoryTheory.Bicategory.Tests.IdentityCapImportIntegrity.CanonicalReuse
