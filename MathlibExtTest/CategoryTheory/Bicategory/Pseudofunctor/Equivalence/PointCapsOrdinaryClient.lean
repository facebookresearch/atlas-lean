/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.AppWhiskering

/-!
# Whole pointwise adjunction and rebasing clients

The three bicategories have independent universe triples. Each conclusion
compares the complete selected adjoint equivalence, including its actual
inverse and both caps. Endpoint rebasing uses heterogeneous equality of the
whole evaluated equivalence rather than an equality of just one component.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.EquivalencePointCapsOrdinaryClient

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

example {P Q R : A ⥤ᵖ B} (E : Bicategory.Equivalence P Q)
    (F : Bicategory.Equivalence Q R) (a : A) :
    Bicategory.Equivalence.appEquiv (E.transViaAdjunction F) a =
      (Bicategory.Equivalence.appEquiv E a).transViaAdjunction
        (Bicategory.Equivalence.appEquiv F a) :=
  Bicategory.Equivalence.appEquiv_transViaAdjunction E F a

example (K : A ⥤ᵖ B) {P Q : B ⥤ᵖ C}
    (E : Bicategory.Equivalence P Q) (a : A) :
    Bicategory.Equivalence.appEquiv (equivPfWhiskerLeft K E) a =
      Bicategory.Equivalence.appEquiv E (K.obj a) :=
  equivPfWhiskerLeft_appEquiv K E a

example {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ B}
    (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) (a : A) :
    HEq ((Bicategory.Equivalence.rebase hp hq E).appEquiv a) (E.appEquiv a) :=
  rebase_appEquiv_heq hp hq E a

end CategoryTheory.Pseudofunctor.EquivalencePointCapsOrdinaryClient

#print axioms CategoryTheory.Bicategory.Equivalence.appEquiv_transViaAdjunction
#print axioms CategoryTheory.Pseudofunctor.equivPfWhiskerLeft_appEquiv
#print axioms CategoryTheory.Pseudofunctor.rebase_appEquiv_heq
