/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
import MathlibExt.CategoryTheory.Bicategory.Adjunction.RightTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IconAdjunction
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportAdjunction
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportLiftAdjunction
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.Naturality
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.RightTransport
import MathlibExt.CategoryTheory.Bicategory.Adjunction.IdentityCaps
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Opposite
import MathlibExt.CategoryTheory.Bicategory.Adjunction.ConjugatePostcomposition
import MathlibExt.CategoryTheory.Bicategory.Adjunction.FivefoldComposition
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportAdjunctionTest
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportLiftAdjunctionTest
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.IconAdjunctionTest
import MathlibExtTest.CategoryTheory.Bicategory.Adjunction.Mate.HCompTests
import MathlibExtTest.CategoryTheory.Bicategory.Adjunction.Mate.NaturalityTests
import MathlibExtTest.CategoryTheory.Bicategory.Adjunction.OppositeIntegrity

noncomputable section

namespace CategoryTheory
open Bicategory

universe u v w u₂ v₂ w₂

section OriginalCaps
variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f f′ : a ⟶ b} {g g′ : b ⟶ a}

example (J : f ⊣ g) (i : g′ ≅ g) :
    (J.ofIsoRight i).unit = J.unit ≫ f ◁ i.inv := rfl

example (J : f ⊣ g) (i : g′ ≅ g) :
    (J.ofIsoRight i).counit = i.hom ▷ f ≫ J.counit := rfl

example (J : f ⊣ g) (i : f ≅ f′) :
    (J.ofIsoLeft i).unit = J.unit ≫ i.hom ▷ g := rfl

example (J : f ⊣ g) (i : f ≅ f′) :
    (J.ofIsoLeft i).counit = g ◁ i.inv ≫ J.counit := rfl
end OriginalCaps

section ProductCaps
variable {B : Type u} [Bicategory.{w, v} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {a b : B} {c d : C} {f : a ⟶ b} {g : b ⟶ a}
  {h : c ⟶ d} {k : d ⟶ c}

example (J : f ⊣ g) (K : h ⊣ k) :
    (Bicategory.Adjunction.prodAdj J K).unit = (J.unit, K.unit) := rfl

example (J : f ⊣ g) (K : h ⊣ k) :
    (Bicategory.Adjunction.prodAdj J K).counit = (J.counit, K.counit) := rfl
end ProductCaps

section ChoiceCaps
variable {B : Type u} [Bicategory.{w, v} B]

example (d e : Bicategory.CompositionTransport.Data (B := B))
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (J : f ⊣ g) :
    Bicategory.CompositionTransport.changeAdjunction d e
      ((Bicategory.CompositionTransport.lift d).mapAdjunction J) =
        (Bicategory.CompositionTransport.lift e).mapAdjunction J :=
  Bicategory.CompositionTransport.changeAdjunction_lift d e J

example (d : Bicategory.CompositionTransport.Data (B := B))
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (J : f ⊣ g) :
    ((Bicategory.CompositionTransport.lift d).mapAdjunction J).unit =
      J.unit ≫ (d.comparison a b a).hom.app (f, g) :=
  Bicategory.CompositionTransport.lift_mapAdjunction_unit d J

example (d : Bicategory.CompositionTransport.Data (B := B))
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (J : f ⊣ g) :
    ((Bicategory.CompositionTransport.lift d).mapAdjunction J).counit =
      (d.comparison b a b).inv.app (g, f) ≫ J.counit :=
  Bicategory.CompositionTransport.lift_mapAdjunction_counit d J
end ChoiceCaps

end CategoryTheory

#print axioms CategoryTheory.Bicategory.Adjunction.ofIsoLeft
#print axioms CategoryTheory.Bicategory.Adjunction.ofIsoRight
#print axioms CategoryTheory.Bicategory.Adjunction.prodAdj
#print axioms CategoryTheory.Pseudofunctor.Icon.mapAdjunction_naturality
#print axioms CategoryTheory.Bicategory.CompositionTransport.changeAdjunction_lift
