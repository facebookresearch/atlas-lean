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

import MathlibExt.CategoryTheory.Tricategory.DoublyDegenerate.IdentityEnd

/-!
# Doubly-degenerate identity-end bridge client test

Focused buildable client for the accepted
`Tricategory.DoublyDegenerate.IdentityEnd` API.

Exercises `idEndEquivEnd` / `endEquivIdEnd`, the paired functors `idToEnd` /
`endToId`, their object and morphism projection lemmas, and equality reflection
through the recorded `Faithful` instances. Pins the orientation of
`DD.id_eq_line` (identity to line, with the reverse bridge using `symm`).
Uses only the given 1-cell equality via path induction; no `Subsingleton`
reasoning on 2-cells or 3-cells is introduced.

Mathematical source: Cheng–Gurski §2.3 (doubly-degenerate tricategories have one
object and one 1-cell up to equality, so 2-endomorphisms read on the line or on
the identity). Strategy only; all Lean claims here are concrete API checks.

Regression value: guards the equivalence direction (`IdEnd ≌ End2` versus
`End2 ≌ IdEnd`), the functor–equivalence pairing (`idToEnd` is
`idEndEquivEnd.functor`, `endToId` is `endEquivIdEnd.functor`), the
`HEq`-projection statements, and the faithfulness reflection flow used by later
X8 conjugation work. A change that flips `id_eq_line`, reorients a bridge, or
weakens a `Faithful` instance fails this file.
-/

namespace CategoryTheory.Tricategory.DoublyDegenerateIdentityEndTest

open CategoryTheory
open CategoryTheory.Tricategory.DoublyDegenerate

universe x w v u

variable {B : Type u} [CategoryTheory.Tricategory.{x, w, v, u} B]
  [DD : CategoryTheory.Tricategory.DoublyDegenerate.{x, w, v, u} B]

section Orientation

-- Orientation of the accepted 1-cell equality: identity to line.
example : (𝟙 DD.pt : DD.pt ⟶ DD.pt) = DD.line :=
  DD.id_eq_line

-- Symmetric orientation, used by the reverse bridge.
example : DD.line = (𝟙 DD.pt : DD.pt ⟶ DD.pt) :=
  DD.id_eq_line.symm

-- Forward bridge direction is pinned to `IdEnd ≌ End2`.
example : IdEnd (B := B) ≌ DD.End2 :=
  idEndEquivEnd

-- Reverse bridge direction is pinned to `End2 ≌ IdEnd`.
example : DD.End2 ≌ IdEnd (B := B) :=
  endEquivIdEnd

-- Forward bridge is transport along `id_eq_line`, not its symmetric.
example : idEndEquivEnd (B := B) = transportEnd (𝟙 DD.pt) DD.line DD.id_eq_line :=
  rfl

-- Reverse bridge is transport along the symmetric equality.
example : endEquivIdEnd (B := B) =
    transportEnd DD.line (𝟙 DD.pt) DD.id_eq_line.symm :=
  rfl

end Orientation

section FunctorPairing

-- Paired functors are exactly the equivalence functors.
example : idToEnd (B := B) = idEndEquivEnd.functor :=
  rfl

example : endToId (B := B) = endEquivIdEnd.functor :=
  rfl

example (X : IdEnd (B := B)) : idToEnd.obj X ⟶ idToEnd.obj X :=
  𝟙 (idToEnd.obj X)

example (X : DD.End2) : endToId.obj X ⟶ endToId.obj X :=
  𝟙 (endToId.obj X)

end FunctorPairing

section Projections

-- Object projections are heterogeneously equal to the input.
example (X : IdEnd (B := B)) : HEq (idToEnd.obj X) X :=
  idToEnd_obj_heq X

example (X : DD.End2) : HEq (endToId.obj X) X :=
  endToId_obj_heq X

-- Morphism projections are heterogeneously equal to the input 3-cell.
example {X Y : IdEnd (B := B)} (Γ : X ⟶ Y) : HEq (idToEnd.map Γ) Γ :=
  idToEnd_map_heq Γ

example {X Y : DD.End2} (Γ : X ⟶ Y) : HEq (endToId.map Γ) Γ :=
  endToId_map_heq Γ

-- Explicit cast form of the generic transport object projection.
example (X : IdEnd (B := B)) :
    (transportEnd (𝟙 DD.pt) DD.line DD.id_eq_line).functor.obj X =
      DD.id_eq_line ▸ X :=
  transportEnd_obj_cast _ _ _ _

-- Generic transport projections specialize to the paired functors.
example (X : IdEnd (B := B)) :
    HEq ((transportEnd (𝟙 DD.pt) DD.line DD.id_eq_line).functor.obj X) X :=
  transportEnd_obj_heq _ _ _ _

example {X Y : DD.End2} (Γ : X ⟶ Y) :
    HEq ((transportEnd DD.line (𝟙 DD.pt) DD.id_eq_line.symm).functor.map Γ) Γ :=
  transportEnd_map_heq _ _ _ _

end Projections

section Reflection

-- Equality reflection through forward faithfulness.
example {X Y : IdEnd (B := B)} {Γ₁ Γ₂ : X ⟶ Y}
    (h : idToEnd.map Γ₁ = idToEnd.map Γ₂) : Γ₁ = Γ₂ :=
  Functor.map_injective idToEnd h

-- Equality reflection through reverse faithfulness.
example {X Y : DD.End2} {Γ₁ Γ₂ : X ⟶ Y}
    (h : endToId.map Γ₁ = endToId.map Γ₂) : Γ₁ = Γ₂ :=
  Functor.map_injective endToId h

-- Recorded faithfulness instances elaborate.
example : (idToEnd (B := B)).Faithful :=
  inferInstance

example : (endToId (B := B)).Faithful :=
  inferInstance

-- Recorded fullness, essential surjectivity, and equivalence instances elaborate.
example : (idToEnd (B := B)).Full :=
  inferInstance

example : (idToEnd (B := B)).EssSurj :=
  inferInstance

example : (idToEnd (B := B)).IsEquivalence :=
  inferInstance

example : (endToId (B := B)).Full :=
  inferInstance

example : (endToId (B := B)).EssSurj :=
  inferInstance

example : (endToId (B := B)).IsEquivalence :=
  inferInstance

end Reflection

end CategoryTheory.Tricategory.DoublyDegenerateIdentityEndTest
