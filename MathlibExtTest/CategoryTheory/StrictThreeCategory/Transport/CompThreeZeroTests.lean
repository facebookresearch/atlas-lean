/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.StrictThreeCategory.Transport.CompThreeZero

/-!
# Raw zero-composition transport clients

These clients import only the Basic-level transport leaf and quantify over arbitrary
`StrictThreeData`, without strictness axioms or the tricategory hom bridge.
-/

namespace CategoryTheory.StrictThreeCategory.CompThreeZeroTransportTests

universe u v w x

example (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h k : E.One b c}
    {α α' β β' : E.Two f g} {γ γ' δ δ' : E.Two h k}
    (hα : α = α') (hβ : β = β') (hγ : γ = γ') (hδ : δ = δ')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero (E.castThree hα hβ X) (E.castThree hγ hδ Y) =
      E.castThree (by rw [hα, hγ]) (by rw [hβ, hδ])
        (E.compThreeZero X Y) :=
  StrictThreeCategory.compThreeZero_cast E hα hβ hγ hδ X Y

example (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h k : E.One b c}
    {α α' β β' : E.Two f g} {γ δ : E.Two h k}
    (hα : α = α') (hβ : β = β')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero (E.castThree hα hβ X) Y =
      E.castThree (by rw [hα]) (by rw [hβ]) (E.compThreeZero X Y) :=
  StrictThreeCategory.compThreeZero_cast_left E hα hβ X Y

example (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h k : E.One b c}
    {α β : E.Two f g} {γ γ' δ δ' : E.Two h k}
    (hγ : γ = γ') (hδ : δ = δ')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero X (E.castThree hγ hδ Y) =
      E.castThree (by rw [hγ]) (by rw [hδ]) (E.compThreeZero X Y) :=
  StrictThreeCategory.compThreeZero_cast_right E hγ hδ X Y

/-- info: 'CategoryTheory.StrictThreeCategory.compThreeZero_cast' does not depend on any axioms -/
#guard_msgs in
#print axioms StrictThreeCategory.compThreeZero_cast

/-- info: 'CategoryTheory.StrictThreeCategory.compThreeZero_cast_left' does not depend on any axioms -/
#guard_msgs in
#print axioms StrictThreeCategory.compThreeZero_cast_left

/-- info: 'CategoryTheory.StrictThreeCategory.compThreeZero_cast_right' does not depend on any axioms -/
#guard_msgs in
#print axioms StrictThreeCategory.compThreeZero_cast_right

end CategoryTheory.StrictThreeCategory.CompThreeZeroTransportTests
