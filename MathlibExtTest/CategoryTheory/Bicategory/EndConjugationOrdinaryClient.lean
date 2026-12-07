/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.EndConjugation

/-!
# Ordinary clients of endomorphism conjugation

These examples use the conjugation functors through an ordinary import, so they
see exactly the exposed surface of
`MathlibExt.CategoryTheory.Bicategory.EndConjugation`.

Both orientations are exercised: the two functors themselves, their object and
map projections in the original diagrammatic order, the equivalence statement in
both its theorem and instance forms, and faithfulness. The supplied adjoint
equivalence is never replaced: each projection states the whiskered composite of
`e.hom` and `e.inv` on the right-hand side, and the inverse orientation is read
through `e.symm` exactly as the module defines it.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExtTest.Bicategory.EndConjugationOrdinaryClient

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Bicategory.EndConjugation

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

section Forward

/-- The conjugation functor between endomorphism categories. -/
example (e : a ≌ b) : (a ⟶ a) ⥤ (b ⟶ b) :=
  conjugationFunctor e

/-- Its object map is the supplied diagrammatic triple composite. -/
example (e : a ≌ b) (X : a ⟶ a) :
    (conjugationFunctor e).obj X = e.inv ≫ X ≫ e.hom :=
  conjugationFunctor_obj e X

/-- Its map is whiskering by the supplied cells on both sides. -/
example (e : a ≌ b) {X Y : a ⟶ a} (θ : X ⟶ Y) :
    (conjugationFunctor e).map θ = e.inv ◁ (θ ▷ e.hom) :=
  conjugationFunctor_map e θ

/-- The functor is an equivalence of categories, in theorem form. -/
example (e : a ≌ b) : (conjugationFunctor e).IsEquivalence :=
  conjugationFunctor_isEquivalence e

/-- The same statement is available by instance search. -/
example (e : a ≌ b) : (conjugationFunctor e).IsEquivalence :=
  inferInstance

/-- Faithfulness is available by instance search. -/
example (e : a ≌ b) : Functor.Faithful (conjugationFunctor e) :=
  inferInstance

end Forward

section Inverse

/-- The inverse-orientation conjugation functor. -/
example (e : a ≌ b) : (b ⟶ b) ⥤ (a ⟶ a) :=
  invConjugationFunctor e

/-- It is conjugation by the symmetric equivalence, not a new construction. -/
example (e : a ≌ b) :
    invConjugationFunctor e = conjugationFunctor e.symm :=
  rfl

/-- Its object map reverses the roles of the two supplied cells. -/
example (e : a ≌ b) (Y : b ⟶ b) :
    (invConjugationFunctor e).obj Y = e.hom ≫ Y ≫ e.inv :=
  invConjugationFunctor_obj e Y

/-- Its map whiskers by the two supplied cells in the reversed order. -/
example (e : a ≌ b) {Y Z : b ⟶ b} (θ : Y ⟶ Z) :
    (invConjugationFunctor e).map θ = e.hom ◁ (θ ▷ e.inv) :=
  invConjugationFunctor_map e θ

/-- The inverse orientation is an equivalence, by instance search. -/
example (e : a ≌ b) : (invConjugationFunctor e).IsEquivalence :=
  inferInstance

/-- The inverse orientation is faithful, by instance search. -/
example (e : a ≌ b) : Functor.Faithful (invConjugationFunctor e) :=
  inferInstance

end Inverse

end MathlibExtTest.Bicategory.EndConjugationOrdinaryClient

end

#print axioms CategoryTheory.Bicategory.EndConjugation.conjugationFunctor
#print axioms CategoryTheory.Bicategory.EndConjugation.conjugationFunctor_isEquivalence
#print axioms CategoryTheory.Bicategory.EndConjugation.invConjugationFunctor
