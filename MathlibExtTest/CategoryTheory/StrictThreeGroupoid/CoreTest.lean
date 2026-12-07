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

import MathlibExt.CategoryTheory.StrictThreeGroupoid.Basic

/-!
# Core consumer test for top reversal and the forgetful functor

Compact public-API checks for `StrictThreeGroupoid.map_invThreeTwo` and the
`forget` functor to strict 3-categories. Reversal preservation is consumed by
direct application and by `simp`; `forget` is pinned as identity on objects
and homs with inferred `Full`/`Faithful` instances and their cancellation and
preimage round-trips.

## Important nonclaims

* No groupoid construction, attachment, globe, or counterexample content lives here.
* Preservation and fullness are consumed, not re-established.
-/

namespace CategoryTheory.StrictThreeGroupoid.CoreTest

open CategoryTheory

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

-- Direct application: the six cell indices are inferred from `F` and `Γ`.
-- Fails if `map_invThreeTwo` changes shape or stops inferring implicits.
example {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    F.mapThree (G.invThreeTwo Γ) = H.invThreeTwo (F.mapThree Γ) :=
  StrictThreeGroupoid.map_invThreeTwo F Γ

-- Simp inference: the rewrite fires without being named.
-- Fails if the `@[simp]` tag on `map_invThreeTwo` is dropped.
example {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    F.mapThree (G.invThreeTwo Γ) = H.invThreeTwo (F.mapThree Γ) := by
  simp

-- Faithfulness is found by typeclass inference.
example : Functor.Faithful
    (StrictThreeGroupoid.forget :
      StrictThreeGroupoid.{u₁, v₁, w₁, x₁} ⥤
        StrictThreeCategory.{u₁, v₁, w₁, x₁}) :=
  inferInstance

-- Fullness is found by typeclass inference.
example : Functor.Full
    (StrictThreeGroupoid.forget :
      StrictThreeGroupoid.{u₁, v₁, w₁, x₁} ⥤
        StrictThreeCategory.{u₁, v₁, w₁, x₁}) :=
  inferInstance

-- Objects are forgotten by projection, definitionally.
example (C : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}) :
    StrictThreeGroupoid.forget.obj C = C.toStrictThreeCategory :=
  rfl

-- Homs are forgotten by identity, definitionally.
example {X Y : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}} (F : X ⟶ Y) :
    StrictThreeGroupoid.forget.map F = F :=
  rfl

-- Faithfulness cancels through inference without naming the instance.
example {X Y : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}} {F G : X ⟶ Y}
    (h : StrictThreeGroupoid.forget.map F = StrictThreeGroupoid.forget.map G) :
    F = G :=
  Functor.map_injective StrictThreeGroupoid.forget h

-- Fullness round-trips through the inferred preimage.
example {X Y : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    (g : StrictThreeGroupoid.forget.obj X ⟶ StrictThreeGroupoid.forget.obj Y) :
    StrictThreeGroupoid.forget.map
      (Functor.preimage StrictThreeGroupoid.forget g) = g :=
  Functor.map_preimage StrictThreeGroupoid.forget g

end CategoryTheory.StrictThreeGroupoid.CoreTest
