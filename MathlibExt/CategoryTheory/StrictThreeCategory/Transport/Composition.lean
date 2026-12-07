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

public import MathlibExt.CategoryTheory.StrictThreeCategory.Transport.CompThreeZero

/-!
# Raw transport through strict-three composition

Reusable equality-induction lemmas for moving one- and two-layer transports
through 2- and 3-cell compositions.  The three zero-composition lemmas already
provided by `Transport.CompThreeZero` are reused rather than redeclared.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

universe u v w x

/-! ## Transport through composition -/

/-- Transporting the left factor commutes with horizontal 2-cell composition. -/
theorem compTwoZero_cast_left (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f f' g g' : E.One a b} {h k : E.One b c}
    (hf : f = f') (hg : g = g')
    (X : E.Two f g) (Y : E.Two h k) :
    E.compTwoZero (E.castTwo hf hg X) Y =
      E.castTwo (by rw [hf]) (by rw [hg]) (E.compTwoZero X Y) := by
  subst hf
  subst hg
  rfl

/-- Transporting the right factor commutes with horizontal 2-cell composition. -/
theorem compTwoZero_cast_right (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h h' k k' : E.One b c}
    (hh : h = h') (hk : k = k')
    (X : E.Two f g) (Y : E.Two h k) :
    E.compTwoZero X (E.castTwo hh hk Y) =
      E.castTwo (by rw [hh]) (by rw [hk]) (E.compTwoZero X Y) := by
  subst hh
  subst hk
  rfl

/-- Transporting both factors commutes with vertical 2-cell composition. -/
theorem compTwoOne_cast (E : StrictThreeData.{u, v, w, x}) {a b : E.Obj}
    {f f' g g' h h' : E.One a b}
    (hf : f = f') (hg : g = g') (hh : h = h')
    (X : E.Two f g) (Y : E.Two g h) :
    E.compTwoOne (E.castTwo hf hg X) (E.castTwo hg hh Y) =
      E.castTwo hf hh (E.compTwoOne X Y) := by
  subst hf
  subst hg
  subst hh
  rfl

/-- Transporting the left factor commutes with 1-composition of 3-cells. -/
theorem compThreeOne_cast_left (E : StrictThreeData.{u, v, w, x}) {a b : E.Obj}
    {f g h : E.One a b} {α α' β β' : E.Two f g} {γ δ : E.Two g h}
    (hα : α = α') (hβ : β = β')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeOne (E.castThree hα hβ X) Y =
      E.castThree (by rw [hα]) (by rw [hβ]) (E.compThreeOne X Y) := by
  subst hα
  subst hβ
  rfl

/-- Transporting the right factor commutes with 1-composition of 3-cells. -/
theorem compThreeOne_cast_right (E : StrictThreeData.{u, v, w, x}) {a b : E.Obj}
    {f g h : E.One a b} {α β : E.Two f g} {γ γ' δ δ' : E.Two g h}
    (hγ : γ = γ') (hδ : δ = δ')
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeOne X (E.castThree hγ hδ Y) =
      E.castThree (by rw [hγ]) (by rw [hδ]) (E.compThreeOne X Y) := by
  subst hγ
  subst hδ
  rfl

/-- Transporting both factors commutes with 2-composition of 3-cells. -/
theorem compThreeTwo_cast (E : StrictThreeData.{u, v, w, x}) {a b : E.Obj}
    {f g : E.One a b} {α α' β β' γ γ' : E.Two f g}
    (hα : α = α') (hβ : β = β') (hγ : γ = γ')
    (X : E.Three α β) (Y : E.Three β γ) :
    E.compThreeTwo (E.castThree hα hβ X) (E.castThree hβ hγ Y) =
      E.castThree hα hγ (E.compThreeTwo X Y) := by
  subst hα
  subst hβ
  subst hγ
  rfl

/-- Two-layer transport of the left factor commutes with 0-composition. -/
theorem compThreeZero_castOver_left (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f f' g g' : E.One a b} {h k : E.One b c}
    (hf : f = f') (hg : g = g')
    {α β : E.Two f g} {γ δ : E.Two h k}
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero (E.castThreeOver hf hg X) Y =
      E.castThree
        (by subst hf; subst hg; rfl) (by subst hf; subst hg; rfl)
        (E.castThreeOver (by rw [hf]) (by rw [hg])
          (E.compThreeZero X Y)) := by
  subst hf
  subst hg
  rfl

/-- Two-layer transport of the right factor commutes with 0-composition. -/
theorem compThreeZero_castOver_right (E : StrictThreeData.{u, v, w, x}) {a b c : E.Obj}
    {f g : E.One a b} {h h' k k' : E.One b c}
    (hh : h = h') (hk : k = k')
    {α β : E.Two f g} {γ δ : E.Two h k}
    (X : E.Three α β) (Y : E.Three γ δ) :
    E.compThreeZero X (E.castThreeOver hh hk Y) =
      E.castThree
        (by subst hh; subst hk; rfl) (by subst hh; subst hk; rfl)
        (E.castThreeOver (by rw [hh]) (by rw [hk])
          (E.compThreeZero X Y)) := by
  subst hh
  subst hk
  rfl

end StrictThreeCategory
end CategoryTheory
