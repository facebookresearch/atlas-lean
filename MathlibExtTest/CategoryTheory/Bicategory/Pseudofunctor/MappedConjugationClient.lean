/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Conjugate.Attr
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.MateTransport.Conjugate
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.IsoTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.ChoiceTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.MateNaturality
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.AdjunctionReflection
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.InverseConjugate

/-!
# Clients of mapped conjugates and mates

These examples combine the mapped conjugate, Iso-transport, chosen-transport,
unit-square, reflection and equality-transport APIs through ordinary imports.
Source and target bicategories have independent object, one-cell and two-cell
universes. The two mapped adjunctions are always the actual images of the
original adjunctions, with their weak identity and composition constraints.
The final command registers a mapped conjugate rule and a mapped adjunction
constructor with the conjugate rule attributes and reads both back.
-/

set_option autoImplicit false

noncomputable section

namespace CategoryTheory.MappedConjugationClient

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB w v u

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]

/-- A conjugate across a mapped left-adjoint transport is the image of the
conjugate across the original transport. -/
example (F : A ⥤ᵖ B) {a b : A} {l₁ l₁' l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₁ ≅ l₁') (φ : l₂ ⟶ l₁') :
    conjugateEquiv ((F.mapAdjunction adj₁).ofIsoLeft (F.map₂Iso e)) (F.mapAdjunction adj₂)
        (F.map₂ φ) =
      F.map₂ (conjugateEquiv (adj₁.ofIsoLeft e) adj₂ φ) := by
  have h := Pseudofunctor.mapConjugateEquiv F (adj₁.ofIsoLeft e) adj₂ φ
  rw [Pseudofunctor.mapAdjunction_ofIsoLeft] at h
  exact h

/-- The inverse conjugate across a mapped right-adjoint transport is the image
of the inverse conjugate across the original transport. -/
example (F : A ⥤ᵖ B) {a b : A} {l₁ l₂ : a ⟶ b} {r₁ r₁' r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : r₁' ≅ r₁) (ψ : r₁' ⟶ r₂) :
    (conjugateEquiv ((F.mapAdjunction adj₁).ofIsoRight (F.map₂Iso e))
        (F.mapAdjunction adj₂)).symm (F.map₂ ψ) =
      F.map₂ ((conjugateEquiv (adj₁.ofIsoRight e) adj₂).symm ψ) := by
  have h := Pseudofunctor.mapConjugateEquiv_symm F (adj₁.ofIsoRight e) adj₂ ψ
  rw [Pseudofunctor.mapAdjunction_ofIsoRight] at h
  exact h

/-- A conjugate between two adjunctions of image one-morphisms is the image of
the conjugate between their reflected adjunctions. -/
example (F : A ⥤ᵖ B) {a b : A} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    [(F.toPrelaxFunctor.mapFunctor a a).Full] [(F.toPrelaxFunctor.mapFunctor b b).Full]
    [(F.toPrelaxFunctor.mapFunctor a b).Faithful]
    [(F.toPrelaxFunctor.mapFunctor b a).Faithful]
    (adj₁ : F.map l₁ ⊣ F.map r₁) (adj₂ : F.map l₂ ⊣ F.map r₂) (φ : l₂ ⟶ l₁) :
    conjugateEquiv adj₁ adj₂ (F.map₂ φ) =
      F.map₂ (conjugateEquiv (F.reflectAdjunction adj₁) (F.reflectAdjunction adj₂) φ) := by
  have h := Pseudofunctor.mapConjugateEquiv F (F.reflectAdjunction adj₁)
    (F.reflectAdjunction adj₂) φ
  rw [Pseudofunctor.mapAdjunction_reflectAdjunction,
    Pseudofunctor.mapAdjunction_reflectAdjunction] at h
  exact h

/-- The adjunction of a mapped adjoint equivalence and of its symmetric
equivalence are the actual mapped adjunctions. -/
example (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    (F.mapEquivalenceViaAdjunction e).toAdjunction = F.mapAdjunction e.toAdjunction ∧
      (F.mapEquivalenceViaAdjunction e).symm.toAdjunction =
        F.mapAdjunction e.symm.toAdjunction :=
  ⟨Pseudofunctor.mapEquivalenceViaAdjunction_toAdjunction F e,
    Pseudofunctor.mapEquivalenceViaAdjunction_symm_adjunction F e⟩

/-- The mate of an inverse naturality cell along two mapped copies of one
adjunction is the naturality cell of the right adjoint. -/
example {F G : A ⥤ᵖ B} (θ : Pseudofunctor.StrongTrans F G) {x y : A}
    {u : x ⟶ y} {u' : y ⟶ x} (adju : u ⊣ u') :
    mateEquiv (F.mapAdjunction adju) (G.mapAdjunction adju) (θ.naturality u).inv =
      (θ.naturality u').hom :=
  Pseudofunctor.StrongTrans.mapAdjunction_naturality θ adju

/-- Both directions of an equivalence's naturality are conjugated to the
corresponding directions of the inverse transformation's naturality. -/
example {P Q : A ⥤ᵖ B} (E : Bicategory.Equivalence P Q) {a b : A}
    {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    conjugateEquiv
        ((Bicategory.Equivalence.appEquiv E a).toAdjunction.comp (Q.mapAdjunction adj))
        ((P.mapAdjunction adj).comp (Bicategory.Equivalence.appEquiv E b).toAdjunction)
        (E.hom.naturality f).hom = (E.inv.naturality g).hom ∧
      conjugateEquiv
        ((P.mapAdjunction adj).comp (Bicategory.Equivalence.appEquiv E b).toAdjunction)
        ((Bicategory.Equivalence.appEquiv E a).toAdjunction.comp (Q.mapAdjunction adj))
        (E.hom.naturality f).inv = (E.inv.naturality g).inv :=
  ⟨Bicategory.Equivalence.conjugate_hom_naturality E adj,
    Bicategory.Equivalence.conjugate_inv_naturality E adj⟩

/-- In a strict bicategory, if the first unit and second counit are equality
morphisms, the inverse conjugate of an identity is the equality morphism. -/
example {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C] {a b : C}
    {l₁ l₂ : a ⟶ b} {r : b ⟶ a} (adj₁ : l₁ ⊣ r) (adj₂ : l₂ ⊣ r)
    (hUnit : IsEqualityMorphism adj₁.unit) (hCounit : IsEqualityMorphism adj₂.counit)
    (h : l₂ = l₁) :
    (conjugateEquiv adj₁ adj₂).symm (𝟙 r) = eqToHom h := by
  have hId : IsEqualityMorphism (𝟙 r) := by
    simpa using isEqualityMorphism_eqToHom (rfl : r = r)
  exact isEqualityMorphism_eq
    (isEqualityMorphism_conjugateInv adj₁ adj₂ hUnit hCounit hId)
    (isEqualityMorphism_eqToHom h)

end CategoryTheory.MappedConjugationClient

attribute [conjugate] CategoryTheory.Pseudofunctor.mapConjugateEquiv
attribute [conjugate_adj] CategoryTheory.Pseudofunctor.mapAdjunction

run_cmd Lean.Elab.Command.liftCoreM do
  let rules ← CategoryTheory.Bicategory.Conjugate.getConjugateRules
  unless rules.contains ``CategoryTheory.Pseudofunctor.mapConjugateEquiv do
    throwError "the mapped conjugate rule is not registered"
  let adjunctions ← CategoryTheory.Bicategory.Conjugate.getConjugateAdjs
  unless adjunctions.contains ``CategoryTheory.Pseudofunctor.mapAdjunction do
    throwError "the mapped adjunction constructor is not registered"
