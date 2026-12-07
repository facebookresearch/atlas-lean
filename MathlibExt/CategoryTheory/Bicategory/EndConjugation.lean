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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence

/-!
# Conjugation equivalence on bicategorical endomorphism categories

In a bicategory `B`, a specified adjoint equivalence `e : a ≌ b` induces a
functor between endomorphism categories `(a ⟶ a) ⥤ (b ⟶ b)` by conjugation:
on objects `X ↦ e.inv ≫ X ≫ e.hom` in diagrammatic order, and on 2-morphisms
by the corresponding left/right whiskering `θ ↦ e.inv ◁ (θ ▷ e.hom)`.

The functor is defined as the composite of the existing postcomposition and
precomposition functors, so no functor laws are rebuilt. It is an equivalence
of categories (hence faithful) by composition of the pinned
`isEquivalence_postcomp` / `isEquivalence_precomp` results. The inverse
orientation is conjugation by `e.symm`.

This is generic bicategory infrastructure with no further hypotheses.

## Main definitions

* `EndConjugation.conjugationFunctor` — conjugation `(a ⟶ a) ⥤ (b ⟶ b)`.
* `EndConjugation.conjugationFunctor_obj` — object projection `e.inv ≫ X ≫ e.hom`.
* `EndConjugation.conjugationFunctor_map` — map projection `e.inv ◁ (θ ▷ e.hom)`.
* `EndConjugation.conjugationFunctor_isEquivalence` — the functor is an equivalence.
* `EndConjugation.conjugationFunctor_faithful` — the functor is faithful.
* `EndConjugation.invConjugationFunctor` — inverse orientation `(b ⟶ b) ⥤ (a ⟶ a)`.
* `EndConjugation.invConjugationFunctor_obj` — inverse object projection.
* `EndConjugation.invConjugationFunctor_map` — inverse map projection.
-/

@[expose] public section

namespace CategoryTheory
namespace Bicategory
namespace EndConjugation

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Conjugation functor on endomorphism categories induced by an adjoint
equivalence `e : a ≌ b`, sending `X` to `e.inv ≫ X ≫ e.hom`.

Defined as `(postcomp a e.hom) ⋙ (precomp b e.inv)` so that the object map is
definitionally the diagrammatic triple composite. -/
def conjugationFunctor (e : a ≌ b) : (a ⟶ a) ⥤ (b ⟶ b) :=
  postcomp a e.hom ⋙ precomp b e.inv

/-- Object projection of the conjugation functor. -/
@[simp]
theorem conjugationFunctor_obj (e : a ≌ b) (X : a ⟶ a) :
    (conjugationFunctor e).obj X = e.inv ≫ X ≫ e.hom :=
  rfl

/-- Map projection of the conjugation functor: whiskering on both sides. -/
@[simp]
theorem conjugationFunctor_map (e : a ≌ b) {X Y : a ⟶ a} (θ : X ⟶ Y) :
    (conjugationFunctor e).map θ = e.inv ◁ (θ ▷ e.hom) :=
  rfl

/-- The conjugation functor is an equivalence of categories, by composition of
the pinned postcomposition and precomposition equivalences. -/
theorem conjugationFunctor_isEquivalence (e : a ≌ b) :
    (conjugationFunctor e).IsEquivalence := by
  have hpost : (postcomp a e.hom).IsEquivalence :=
    isEquivalence_postcomp a e
  have hpre : (precomp b e.inv).IsEquivalence := by
    simpa using isEquivalence_precomp e.symm b
  simpa [conjugationFunctor] using
    (inferInstance : ((postcomp a e.hom) ⋙ (precomp b e.inv)).IsEquivalence)

/-- The conjugation functor is an equivalence of categories (instance form). -/
instance conjugationFunctor_isEquivalence_inst (e : a ≌ b) :
    (conjugationFunctor e).IsEquivalence :=
  conjugationFunctor_isEquivalence e

/-- The conjugation functor is faithful. -/
instance conjugationFunctor_faithful (e : a ≌ b) :
    Functor.Faithful (conjugationFunctor e) :=
  inferInstance

/-- Inverse-orientation conjugation functor `(b ⟶ b) ⥤ (a ⟶ a)` induced by
`e : a ≌ b`, defined as conjugation by `e.symm`. -/
def invConjugationFunctor (e : a ≌ b) : (b ⟶ b) ⥤ (a ⟶ a) :=
  conjugationFunctor e.symm

/-- Object projection of the inverse-orientation conjugation functor. -/
@[simp]
theorem invConjugationFunctor_obj (e : a ≌ b) (Y : b ⟶ b) :
    (invConjugationFunctor e).obj Y = e.hom ≫ Y ≫ e.inv :=
  rfl

/-- Map projection of the inverse-orientation conjugation functor. -/
@[simp]
theorem invConjugationFunctor_map (e : a ≌ b) {Y Z : b ⟶ b} (θ : Y ⟶ Z) :
    (invConjugationFunctor e).map θ = e.hom ◁ (θ ▷ e.inv) :=
  rfl

/-- The inverse-orientation conjugation functor is an equivalence. -/
instance invConjugationFunctor_isEquivalence (e : a ≌ b) :
    (invConjugationFunctor e).IsEquivalence :=
  conjugationFunctor_isEquivalence e.symm

/-- The inverse-orientation conjugation functor is faithful. -/
instance invConjugationFunctor_faithful (e : a ≌ b) :
    Functor.Faithful (invConjugationFunctor e) :=
  inferInstance

end EndConjugation
end Bicategory
end CategoryTheory
