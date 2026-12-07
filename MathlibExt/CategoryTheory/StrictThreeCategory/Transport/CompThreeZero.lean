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

public import MathlibExt.CategoryTheory.StrictThreeCategory.Basic

/-!
# Raw zero-composition transport

Transport of raw 3-cells commutes with zero-composition. These lemmas require only
`StrictThreeData` and import only the strict globular core, without the tricategory hom bridge
or strict hom-bicategory evidence.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

universe u v w x

/-- Transporting both factors of a 0-composite of 3-cells is the same as transporting their
0-composite. This only uses the underlying strict-three data, so it is available before any
strictness axioms. -/
theorem compThreeZero_cast (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h k : E.One b c}
    {α α' β β' : E.Two f g} {γ γ' δ δ' : E.Two h k}
    (hα : α = α') (hβ : β = β') (hγ : γ = γ') (hδ : δ = δ')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero (E.castThree hα hβ X) (E.castThree hγ hδ Y) =
      E.castThree (by rw [hα, hγ]) (by rw [hβ, hδ])
        (E.compThreeZero X Y) := by
  subst hα
  subst hβ
  subst hγ
  subst hδ
  rfl

/-- Left-factor specialization of `compThreeZero_cast`. -/
theorem compThreeZero_cast_left (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h k : E.One b c}
    {α α' β β' : E.Two f g} {γ δ : E.Two h k}
    (hα : α = α') (hβ : β = β')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero (E.castThree hα hβ X) Y =
      E.castThree (by rw [hα]) (by rw [hβ]) (E.compThreeZero X Y) := by
  subst hα
  subst hβ
  rfl

/-- Right-factor specialization of `compThreeZero_cast`. -/
theorem compThreeZero_cast_right (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h k : E.One b c}
    {α β : E.Two f g} {γ γ' δ δ' : E.Two h k}
    (hγ : γ = γ') (hδ : δ = δ')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero X (E.castThree hγ hδ Y) =
      E.castThree (by rw [hγ]) (by rw [hδ]) (E.compThreeZero X Y) := by
  subst hγ
  subst hδ
  rfl

end StrictThreeCategory
end CategoryTheory
