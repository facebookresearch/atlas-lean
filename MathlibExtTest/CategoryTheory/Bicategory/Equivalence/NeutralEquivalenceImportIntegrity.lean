/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Equivalence.ChangeHom
import MathlibExt.CategoryTheory.Bicategory.Equivalence.ConjugationComposition
import MathlibExt.CategoryTheory.Bicategory.Equivalence.EqToHom
import MathlibExt.CategoryTheory.Bicategory.Equivalence.EqualityBendingReadback
import MathlibExt.CategoryTheory.Bicategory.Equivalence.InverseImage
import MathlibExt.CategoryTheory.Bicategory.Equivalence.ReflectionBookendStructural
import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.IdentityNaturality
import MathlibExt.CategoryTheory.Bicategory.Equivalence.SymmInvolution
import MathlibExt.CategoryTheory.Bicategory.Equivalence.WholeExt
import MathlibExt.CategoryTheory.Bicategory.UnitorsRecipe.Basic
import MathlibExt.CategoryTheory.Bicategory.UnitorsRecipe.EndpointTransport

/-!
# Ordinary clients of chosen bicategorical equivalence transport

The clients retain complete comparison isomorphisms and both chosen cap maps.
The object, one-cell, and two-cell universes are independent. Equality-boundary
recovery, reversal of squares, and conjugation use their actual supplied data.
-/

noncomputable section

universe u v w

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory.NeutralEquivalenceImportIntegrity

variable {B : Type u} [Bicategory.{w, v} B]

/-- Conjugation supplies a composition comparison without changing the selected endpoint cells. -/
def conjugatedPair {a₀ a₁ a₂ b₀ b₁ b₂ : B}
    (e₀ : SpecifiedEquivalence a₀ b₀) (e₁ : SpecifiedEquivalence a₁ b₁)
    (e₂ : SpecifiedEquivalence a₂ b₂) (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    SpecifiedEquivalence.conjugate e₀ e₁ f ≫ SpecifiedEquivalence.conjugate e₁ e₂ g ≅
      SpecifiedEquivalence.conjugate e₀ e₂ (f ≫ g) :=
  SpecifiedEquivalence.conjugateCompIso e₀ e₁ e₂ f g

example {a b : B} (e : SpecifiedEquivalence a b) :
    SpecifiedEquivalence.conjugate e e (𝟙 b) ≅ 𝟙 a :=
  SpecifiedEquivalence.conjugateIdIso e

/-- A supplied inverse-image comparison is consumed as a whole composition square. -/
def inverseImageSquare {a b c d e : B} (E : Bicategory.Equivalence a b)
    (K : Bicategory.Equivalence e d) (p : a ⟶ c) (q : c ⟶ d)
    {t : b ⟶ e} (i : t ≅ (((E.inv ≫ p) ≫ q) ≫ K.inv)) :
    ((E.hom ≫ t) ≫ K.hom) ≅ p ≫ q :=
  Bicategory.Equivalence.unitCounitImageIso E K p q i

example {a b c d e : B} (E : Bicategory.Equivalence a b)
    (K : Bicategory.Equivalence e d) (p : a ⟶ c) (q : c ⟶ d) :
    ((E.hom ≫ (((E.inv ≫ p) ≫ q) ≫ K.inv)) ≫ K.hom) ≅ p ≫ q :=
  inverseImageSquare E K p q (Iso.refl _)

/-- Forward replacement exposes both cells and both exact whiskered cap records. -/
example {a b : B} (E : Bicategory.Equivalence a b) {f : a ⟶ b} (i : f ≅ E.hom) :
    (E.changeHom i).hom = f ∧ (E.changeHom i).inv = E.inv ∧
      (E.changeHom i).unit = E.unit ≪≫ whiskerRightIso i.symm E.inv ∧
      (E.changeHom i).counit = whiskerLeftIso E.inv i ≪≫ E.counit :=
  ⟨Bicategory.Equivalence.changeHom_hom E i, Bicategory.Equivalence.changeHom_inv E i,
    Bicategory.Equivalence.changeHom_unit E i, Bicategory.Equivalence.changeHom_counit E i⟩

example {a b : B} (E : Bicategory.Equivalence a b) {f : a ⟶ b} (i : f ≅ E.hom) :
    (E.changeHom i).symm'.symm' = E.changeHom i :=
  Bicategory.Equivalence.symm'_symm' _

example {a₀ a₁ b₀ b₁ : B} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (E₀ : Bicategory.Equivalence a₀ b₀) (E₁ : Bicategory.Equivalence a₁ b₁)
    (hh : HEq E₀.hom E₁.hom) (hi : HEq E₀.inv E₁.inv)
    (hu : HEq E₀.unit.hom E₁.unit.hom) (hc : HEq E₀.counit.hom E₁.counit.hom) :
    HEq E₀ E₁ :=
  Bicategory.Equivalence.heq_of_hom_fields ha hb E₀ E₁ hh hi hu hc

example {a b : B} (h : a = b) :
    (Bicategory.Equivalence.eqToEquiv h).hom = eqToHom h ∧
      (Bicategory.Equivalence.eqToEquiv h).inv = eqToHom h.symm :=
  ⟨Bicategory.Equivalence.eqToEquiv_hom h, Bicategory.Equivalence.eqToEquiv_inv h⟩

/-- Reversing an arbitrary equality-boundary square twice retains its complete Iso. -/
example {a₀ a₁ b₀ b₁ : B} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (p : a₀ ⟶ b₀) (q : a₁ ⟶ b₁) (N : p ≫ eqToHom hb ≅ eqToHom ha ≫ q) :
    SpecifiedEquivalence.oppositeEqSquareMate ha hb q p
      (SpecifiedEquivalence.eqSquareMate ha hb p q N) = N :=
  SpecifiedEquivalence.oppositeEqSquareMate_eqSquareMate ha hb p q N

example {a₀ a₁ b₀ b₁ : B} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (p : a₀ ⟶ b₀) (q : a₁ ⟶ b₁) (N : p ≫ eqToHom hb ≅ eqToHom ha ≫ q) :
    (SpecifiedEquivalence.oppositeEqSquareMate ha hb q p
      (SpecifiedEquivalence.eqSquareMate ha hb p q N)).inv = N.inv :=
  congrArg Iso.inv (SpecifiedEquivalence.oppositeEqSquareMate_eqSquareMate ha hb p q N)

/-- Equality-boundary recovery followed by a chosen left recovery preserves the whole core. -/
example {a a' b b' c : B} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g')
    (i : f ≅ g) (E : Bicategory.Equivalence c a') :
    EqualityBendingReadback.leftRead E
      (whiskerLeftIso E.hom (EqualityBendingReadback.recover ha hb hf hg i)) =
        EqualityBendingReadback.recover ha hb hf hg i :=
  EqualityBendingReadback.leftRead_whiskered E _

example {a a' b b' : B} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (i : f ≅ g) :
    HEq (EqualityBendingReadback.recover ha hb hf hg i) i :=
  EqualityBendingReadback.recover_core ha hb hf hg i

example {x y : B} (b : x ⟶ y) (c : y ⟶ x) :
    HEq (ReflectionBookendStructural.rightCorridor rfl rfl (𝟙 x) rfl b b HEq.rfl
      c c HEq.rfl (𝟙 x ≫ b) rfl (b ≫ c) rfl) (whiskerRightIso (λ_ b) c) :=
  ReflectionBookendStructural.right_readback rfl rfl (𝟙 x) rfl b b HEq.rfl
    c c HEq.rfl (𝟙 x ≫ b) rfl (b ≫ c) rfl

example {x y : B} (b : y ⟶ x) (c : x ⟶ y) :
    HEq (ReflectionBookendStructural.leftCorridor rfl rfl rfl (𝟙 x) rfl b b HEq.rfl
      (b ≫ 𝟙 x) HEq.rfl b HEq.rfl c c HEq.rfl (c ≫ b) rfl)
      (whiskerLeftIso c (ρ_ b)) :=
  ReflectionBookendStructural.left_readback rfl rfl rfl (𝟙 x) rfl b b HEq.rfl
    (b ≫ 𝟙 x) HEq.rfl b HEq.rfl c c HEq.rfl (c ≫ b) rfl

example {p q r : B} (ER : Bicategory.Equivalence p r)
    (EL : Bicategory.Equivalence q r) (A : p ⟶ q)
    (μ : ER.inv ≫ (A ≫ EL.hom) ≅ 𝟙 r) :
    (unitTriangleMateIso ER EL A μ).hom =
      EL.toAdjunction.homEquiv₂ (ER.toAdjunction.homEquiv₁.symm μ.hom) ≫
        (ρ_ ER.hom).hom ▷ EL.inv :=
  unitTriangleMateIso_hom ER EL A μ

example {p q r : B} (ER₀ ER₁ : Bicategory.Equivalence p r)
    (EL₀ EL₁ : Bicategory.Equivalence q r) (A₀ A₁ : p ⟶ q)
    (μ₀ : ER₀.inv ≫ (A₀ ≫ EL₀.hom) ≅ 𝟙 r)
    (μ₁ : ER₁.inv ≫ (A₁ ≫ EL₁.hom) ≅ 𝟙 r)
    (hER : ER₀ = ER₁) (hEL : EL₀ = EL₁) (hA : A₀ = A₁) (hμ : HEq μ₀ μ₁) :
    HEq (unitTriangleMateIso ER₀ EL₀ A₀ μ₀) (unitTriangleMateIso ER₁ EL₁ A₁ μ₁) :=
  unitTriangleMateIso_heq ER₀ ER₁ EL₀ EL₁ A₀ A₁ μ₀ μ₁ hER hEL hA hμ

#check @unitorsRecipeIso
#check @unitorsRecipeIso_heq

#print axioms conjugatedPair
#print axioms inverseImageSquare
#print axioms SpecifiedEquivalence.oppositeEqSquareMate_eqSquareMate
#print axioms EqualityBendingReadback.recover_core

end CategoryTheory.Bicategory.NeutralEquivalenceImportIntegrity
