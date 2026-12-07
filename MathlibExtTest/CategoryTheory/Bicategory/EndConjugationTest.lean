/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.EndConjugation
import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Association
import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Pseudofunctor
import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Composition

/-!
# Generic end-conjugation clients

Concise universe-polymorphic checks for `EndConjugation.conjugationFunctor`
and `EndConjugation.invConjugationFunctor`: object and map formulas,
`IsEquivalence` and `Functor.Faithful` inference, and reflection of equality
of parallel 2-cells. The `rfl` pins detect swapped hom/inv orientation or a
missing whisker, without a concrete fixture and without repeating source proofs.
-/

namespace CategoryTheory.Bicategory.EndConjugationTest

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.EndConjugation

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

-- Object formula for the forward conjugation.
example (e : a ≌ b) (X : a ⟶ a) :
    (conjugationFunctor e).obj X = e.inv ≫ X ≫ e.hom :=
  rfl

-- Map formula: both whiskers present.
example (e : a ≌ b) {X Y : a ⟶ a} (θ : X ⟶ Y) :
    (conjugationFunctor e).map θ = e.inv ◁ (θ ▷ e.hom) :=
  rfl

-- Object formula for the inverse orientation.
example (e : a ≌ b) (Y : b ⟶ b) :
    (invConjugationFunctor e).obj Y = e.hom ≫ Y ≫ e.inv :=
  rfl

-- Map formula for the inverse orientation.
example (e : a ≌ b) {Y Z : b ⟶ b} (θ : Y ⟶ Z) :
    (invConjugationFunctor e).map θ = e.hom ◁ (θ ▷ e.inv) :=
  rfl

-- Forward functor is an equivalence.
example (e : a ≌ b) : (conjugationFunctor e).IsEquivalence :=
  inferInstance

-- Forward functor is faithful.
example (e : a ≌ b) : Functor.Faithful (conjugationFunctor e) :=
  inferInstance

-- Inverse functor is an equivalence.
example (e : a ≌ b) : (invConjugationFunctor e).IsEquivalence :=
  inferInstance

-- Inverse functor is faithful.
example (e : a ≌ b) : Functor.Faithful (invConjugationFunctor e) :=
  inferInstance

-- Reflection through the forward functor.
example {X Y : a ⟶ a} {θ₁ θ₂ : X ⟶ Y} (e : a ≌ b)
    (h : (conjugationFunctor e).map θ₁ = (conjugationFunctor e).map θ₂) :
    θ₁ = θ₂ :=
  Functor.map_injective (conjugationFunctor e) h

-- Reflection through the inverse functor.
example {Y Z : b ⟶ b} {θ₁ θ₂ : Y ⟶ Z} (e : a ≌ b)
    (h : (invConjugationFunctor e).map θ₁ = (invConjugationFunctor e).map θ₂) :
    θ₁ = θ₂ :=
  Functor.map_injective (invConjugationFunctor e) h

end CategoryTheory.Bicategory.EndConjugationTest

namespace CategoryTheory.Bicategory.EndConjugationTest

open CategoryTheory Bicategory Pseudofunctor MonoidalCategory
open CategoryTheory.Bicategory.EndConjugation

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- A generic comparison can be consumed after another independent local PF. -/
noncomputable def postcomposedMappedComparison
    (P : A ⥤ᵖ B) (Q : B ⥤ᵖ C) {a b : A} (e : a ≌ b) :
    ((conjugationFunctor e ⋙ P.mapFunctor b b) ⋙
        Q.mapFunctor (P.obj b) (P.obj b)) ≅
      ((P.mapFunctor a a ⋙ invConjugationFunctor (mappedInverseEquivalence P e)) ⋙
        Q.mapFunctor (P.obj b) (P.obj b)) :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents (mapConjugationObjIso P e)
      (fun Γ => mapConjugationObjIso_naturality P e Γ))
    (Q.mapFunctor (P.obj b) (P.obj b))

/-- The full chosen-cap word comparison remains usable under an arbitrary PF. -/
example (Q : B ⥤ᵖ C) {a b c : B} (e : a ≌ b) (f : b ≌ c)
    {U V U' V' : c ⟶ c} (φ : U ≫ V ≅ U' ≫ V') :
    (Q.mapFunctor a a).mapIso
        (conjugationWordIso (e.transViaAdjunction f) U V U' V' φ) =
      (Q.mapFunctor a a).mapIso
        (tensorIso (invConjugationTransViaAdjunctionIso e f U)
            (invConjugationTransViaAdjunctionIso e f V) ≪≫
          (conjugationWordIso e
            ((invConjugationFunctor f).obj U) ((invConjugationFunctor f).obj V)
            ((invConjugationFunctor f).obj U') ((invConjugationFunctor f).obj V')
            (conjugationWordIso f U V U' V' φ) ≪≫
            (tensorIso (invConjugationTransViaAdjunctionIso e f U')
              (invConjugationTransViaAdjunctionIso e f V')).symm)) :=
  congrArg (fun I => (Q.mapFunctor a a).mapIso I)
    (comparisonConjugationWordIso_transViaAdjunction e f φ)

end CategoryTheory.Bicategory.EndConjugationTest
