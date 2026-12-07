/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrictAtPseudofunctor
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrictBundle
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrictReadbacks

/-! The strict bundle retains the specified pseudofunctor, including its comparison isomorphisms. -/

namespace CategoryTheory

open Bicategory

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]

example (F : A ⥤ᵖ B) (h : F.IsStrict) (a : A) {b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    h.toStrictPseudofunctor.toPseudofunctor.mapId a = F.mapId a ∧
      h.toStrictPseudofunctor.toPseudofunctor.mapComp f g = F.mapComp f g :=
  ⟨rfl, rfl⟩

example (P : A ⥤ᵖ B) (I : StrictPseudofunctor A B) (e : I.toPseudofunctor = P) :
    (StrictPseudofunctor.atPseudofunctor P I e).toPseudofunctor = P := rfl

example (P : A ⥤ᵖ B) (h : P.IsStrict) {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    HEq (h.toStrictPseudofunctor.toPseudofunctor.map₂Iso (α_ f g k))
      (α_ (P.map f) (P.map g) (P.map k)) :=
  h.map₂Iso_associator_heq f g k

end CategoryTheory
