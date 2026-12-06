/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.CompositionTransport
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportNaturality
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportWhiskering
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportCoherence
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportFunctor
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Icon
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportComparison
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportRoutes
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportMapping
import MathlibExt.CategoryTheory.Equivalence.CompositionChoicePasting
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportTest
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportNaturalityTest
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportWhiskeringTest
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportCoherenceTest
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportFunctorTest
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportComparisonTest
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportMappingTest

noncomputable section

namespace CategoryTheory
open Bicategory

universe u v w u₁ v₁ w₁ u₂ v₂ w₂

section Routes
variable {B : Type u} [Bicategory.{w, v} B]

example {d e : Bicategory.CompositionTransport.Data (B := B)}
    (r s : Bicategory.CompositionTransport.Route d e) : r.toFunctor = s.toFunctor :=
  Bicategory.CompositionTransport.Route.independent r s

example (d e t : Bicategory.CompositionTransport.Data (B := B)) :
    (Bicategory.CompositionTransport.compare d e).comp
      (Bicategory.CompositionTransport.compare e t) =
        Bicategory.CompositionTransport.compare d t :=
  Bicategory.CompositionTransport.compare_comp d e t
end Routes

section Icons
variable {B : Type u} [Bicategory.{w, v} B]
  {C : Type u₁} [Bicategory.{w₁, v₁} C] {o : B → C}

example {F G : Pseudofunctor.WithObjects o} (a : Pseudofunctor.Icon F G) :
    Pseudofunctor.Icon.comp a a.symm = Pseudofunctor.Icon.refl F :=
  Pseudofunctor.Icon.comp_symm a

example {F G H : Pseudofunctor.WithObjects o}
    (a : Pseudofunctor.Icon F G) (b : Pseudofunctor.Icon G H) :
    (Pseudofunctor.Icon.comp a b).symm = Pseudofunctor.Icon.comp b.symm a.symm :=
  Pseudofunctor.Icon.symm_comp_reverse a b
end Icons

section NaturalComparisons
variable {A : Type u} [Category.{v} A] {B : Type u₁} [Category.{v₁} B]
  {C : Type u₂} [Category.{v₂} C]

example {F F′ : A ⥤ B} {G G′ : B ⥤ C}
    (a : F ≅ F′) (b : G ≅ G′) (x : A) :
    (CompositionChoicePasting.paste a b).hom.app x =
      G.map (a.hom.app x) ≫ b.hom.app (F′.obj x) :=
  CompositionChoicePasting.paste_hom_app a b x
end NaturalComparisons

end CategoryTheory

#print axioms CategoryTheory.Bicategory.CompositionTransport.Obj.bicategory
#print axioms CategoryTheory.Bicategory.CompositionTransport.compare_comp
#print axioms CategoryTheory.Bicategory.CompositionTransport.Route.independent
#print axioms CategoryTheory.Bicategory.CompositionTransport.transport_comp
#print axioms CategoryTheory.Pseudofunctor.Icon.comp_symm
#print axioms CategoryTheory.Pseudofunctor.comp_assoc
#print axioms CategoryTheory.CompositionChoicePasting.paste_trans
