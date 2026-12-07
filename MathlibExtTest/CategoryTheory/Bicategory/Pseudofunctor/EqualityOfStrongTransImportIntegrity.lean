/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityOfStrongTrans

/-!
# Ordinary clients of equality for complete weak pseudofunctors and chosen equivalences

All source and target universe levels remain independent. The source bicategory is
arbitrary. Equality naturalities and both selected adjoint-equivalence caps retain the
whole original records; object components alone are not used as a replacement conclusion.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.Tests.EqualityOfStrongTransImportIntegrity

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]

example {F G : A ⥤ᵖ B} (η : F ⟶ G)
    (hObj : F.obj = G.obj)
    (hApp : ∀ a, HEq (η.app a) (𝟙 (F.obj a)))
    (hNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (η.naturality f)) : F = G :=
  eq_of_equality_strong_trans η hObj hApp hNat

example {F G : A ⥤ᵖ B} (η : F ⟶ G)
    (hFG : F = G)
    (hApp : ∀ a, HEq (η.app a) (𝟙 (F.obj a)))
    (hNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (η.naturality f)) :
    HEq η (StrongTrans.id F) :=
  StrongTrans.heq_id_of_equality_components η hFG hApp hNat

example {F G : A ⥤ᵖ B} (E : Bicategory.Equivalence F G) (hFG : F = G)
    (hHomApp : ∀ a, HEq (E.hom.app a) (𝟙 (F.obj a)))
    (hHomNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (E.hom.naturality f))
    (hInvApp : ∀ a, HEq (E.inv.app a) (𝟙 (G.obj a)))
    (hInvNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (E.inv.naturality f))
    (hUnit : IsEqualityTransport E.unit) (hCounit : IsEqualityTransport E.counit) :
    HEq E (Bicategory.Equivalence.id F) :=
  equivalence_heq_id_of_equality E hFG hHomApp hHomNat hInvApp hInvNat hUnit hCounit

example {F G : A ⥤ᵖ B} (η : F ⟶ G)
    (hObj : F.obj = G.obj)
    (hApp : ∀ a, HEq (η.app a) (𝟙 (F.obj a)))
    (hNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (η.naturality f)) (a : A) :
    HEq (F.mapId a) (G.mapId a) := by
  have h : F = G := eq_of_equality_strong_trans η hObj hApp hNat
  cases h
  rfl

example {F G : A ⥤ᵖ B} (η : F ⟶ G)
    (hObj : F.obj = G.obj)
    (hApp : ∀ a, HEq (η.app a) (𝟙 (F.obj a)))
    (hNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (η.naturality f))
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    HEq (F.mapComp f g) (G.mapComp f g) := by
  have h : F = G := eq_of_equality_strong_trans η hObj hApp hNat
  cases h
  rfl

end CategoryTheory.Pseudofunctor.Tests.EqualityOfStrongTransImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.eq_of_equality_strong_trans
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.heq_id_of_equality_components
#print axioms CategoryTheory.Pseudofunctor.equivalence_heq_id_of_equality
