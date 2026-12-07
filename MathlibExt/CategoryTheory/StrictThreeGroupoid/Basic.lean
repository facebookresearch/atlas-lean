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

public import MathlibExt.CategoryTheory.StrictThreeCategory.Groupoidal
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Strict 3-groupoids (globular Ara–Metayer direction)

Minimal reusable strict 3-groupoids extending `StrictThreeCategory`.

A strict 3-groupoid carries one reverse on 1-cells, two reverses on 2-cells
(vertical and horizontal), and three reverses on 3-cells (along 2-, 1-, and
0-composition). The 25 strict category laws are inherited and never restated.
Cancellation in each top direction is homogeneous; lower-direction
cancellation uses the inherited `castTwo`, `castThree`, and `castThreeOver`
helpers with the reverse laws from lower dimensions.

Morphisms are ordinary `StrictThreeFunctor`s between the underlying strict
3-categories. Reverse cells are preserved by proved uniqueness in all six
directions (`invOne_unique`, `map_invOne`, plus the vertical, horizontal,
top, middle, and bottom analogues), with no extra morphism fields. The
ordinary category of strict 3-groupoids and the forgetful functor to strict
3-categories are packaged below.

Composition and orientation follow `StrictThreeCategory` (diagrammatic order).

## Important nonclaims

* No globes, boundary maps, single-cell attachment, weak-equivalence
  predicate, model-category instance, or left-properness refutation content
  lives here.
* All six reverse operations are primitive; no horizontal reverse is
  identified with a vertical one.
* Uniqueness/preservation lemmas are spelled out in all six directions;
  lower-direction statements carry all necessary transports.
* `forget` is faithful and full by identity on homs, using one morphism type
  (`StrictThreeFunctor` between the underlying strict 3-categories) on both
  sides. This claims no creation or reflection of colimits, and no
  cofibration or weak-equivalence property.
-/

@[expose] public section

namespace CategoryTheory

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

/-- Strict 3-groupoid: a strict 3-category with a reverse for each pair of
dimensions `i > j`: one reverse on 1-cells, two directions on 2-cells, three
directions on 3-cells. Top-direction cancellation is homogeneous;
lower-direction cancellation transports along the reverse laws below it. -/
structure StrictThreeGroupoid extends StrictThreeCategory.{u, v, w, x} where
  /-- The single stored source of all six chosen inverse operations and their laws. -/
  groupoidalData : StrictThreeCategory.GroupoidalData toStrictThreeCategory

namespace StrictThreeGroupoid

/-- The chosen inverse of a 1-cell. -/
abbrev invOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj}
    (f : G.toStrictThreeCategory.One a b) : G.toStrictThreeCategory.One b a :=
  G.groupoidalData.invOne f

theorem invOne_comp (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} (f : G.toStrictThreeCategory.One a b) :
    G.toStrictThreeCategory.compOne (G.invOne f) f = G.toStrictThreeCategory.idOne b :=
  G.groupoidalData.invOne_comp f

theorem compOne_invOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} (f : G.toStrictThreeCategory.One a b) :
    G.toStrictThreeCategory.compOne f (G.invOne f) = G.toStrictThreeCategory.idOne a :=
  G.groupoidalData.compOne_invOne f

/-- The chosen inverse of a 2-cell along its 1-boundary. -/
abbrev invTwoOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) : G.toStrictThreeCategory.Two g f :=
  G.groupoidalData.invTwoOne α

theorem compTwoOne_invTwoOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) :
    G.toStrictThreeCategory.compTwoOne α (G.invTwoOne α) =
      G.toStrictThreeCategory.idTwo f :=
  G.groupoidalData.compTwoOne_invTwoOne α

theorem invTwoOne_compTwoOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) :
    G.toStrictThreeCategory.compTwoOne (G.invTwoOne α) α =
      G.toStrictThreeCategory.idTwo g :=
  G.groupoidalData.invTwoOne_compTwoOne α

/-- The chosen inverse of a 2-cell along its 0-boundary. -/
abbrev invTwoZero (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) :
    G.toStrictThreeCategory.Two (G.invOne f) (G.invOne g) :=
  G.groupoidalData.invTwoZero α

theorem compTwoZero_invTwoZero (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) :
    StrictThreeData.castTwo G.toStrictThreeCategory.toStrictThreeData
        (G.compOne_invOne f) (G.compOne_invOne g)
        (G.toStrictThreeCategory.compTwoZero α (G.invTwoZero α)) =
      G.toStrictThreeCategory.idTwo (G.toStrictThreeCategory.idOne a) :=
  G.groupoidalData.compTwoZero_invTwoZero α

theorem invTwoZero_compTwoZero (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) :
    StrictThreeData.castTwo G.toStrictThreeCategory.toStrictThreeData
        (G.invOne_comp f) (G.invOne_comp g)
        (G.toStrictThreeCategory.compTwoZero (G.invTwoZero α) α) =
      G.toStrictThreeCategory.idTwo (G.toStrictThreeCategory.idOne b) :=
  G.groupoidalData.invTwoZero_compTwoZero α

/-- The chosen inverse of a 3-cell along its 2-boundary. -/
abbrev invThreeTwo (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) : G.toStrictThreeCategory.Three β α :=
  G.groupoidalData.invThreeTwo Γ

theorem compThreeTwo_invThreeTwo (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    G.toStrictThreeCategory.compThreeTwo Γ (G.invThreeTwo Γ) =
      G.toStrictThreeCategory.idThree α :=
  G.groupoidalData.compThreeTwo_invThreeTwo Γ

theorem invThreeTwo_compThreeTwo (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    G.toStrictThreeCategory.compThreeTwo (G.invThreeTwo Γ) Γ =
      G.toStrictThreeCategory.idThree β :=
  G.groupoidalData.invThreeTwo_compThreeTwo Γ

/-- The chosen inverse of a 3-cell along its 1-boundary. -/
abbrev invThreeOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    G.toStrictThreeCategory.Three (G.invTwoOne α) (G.invTwoOne β) :=
  G.groupoidalData.invThreeOne Γ

theorem compThreeOne_invThreeOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    StrictThreeData.castThree G.toStrictThreeCategory.toStrictThreeData
        (G.compTwoOne_invTwoOne α) (G.compTwoOne_invTwoOne β)
        (G.toStrictThreeCategory.compThreeOne Γ (G.invThreeOne Γ)) =
      G.toStrictThreeCategory.idThree (G.toStrictThreeCategory.idTwo f) :=
  G.groupoidalData.compThreeOne_invThreeOne Γ

theorem invThreeOne_compThreeOne (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    StrictThreeData.castThree G.toStrictThreeCategory.toStrictThreeData
        (G.invTwoOne_compTwoOne α) (G.invTwoOne_compTwoOne β)
        (G.toStrictThreeCategory.compThreeOne (G.invThreeOne Γ) Γ) =
      G.toStrictThreeCategory.idThree (G.toStrictThreeCategory.idTwo g) :=
  G.groupoidalData.invThreeOne_compThreeOne Γ

/-- The chosen inverse of a 3-cell along its 0-boundary. -/
abbrev invThreeZero (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    G.toStrictThreeCategory.Three (G.invTwoZero α) (G.invTwoZero β) :=
  G.groupoidalData.invThreeZero Γ

theorem compThreeZero_invThreeZero (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    StrictThreeData.castThree G.toStrictThreeCategory.toStrictThreeData
        (G.compTwoZero_invTwoZero α) (G.compTwoZero_invTwoZero β)
        (StrictThreeData.castThreeOver G.toStrictThreeCategory.toStrictThreeData
          (G.compOne_invOne f) (G.compOne_invOne g)
          (G.toStrictThreeCategory.compThreeZero Γ (G.invThreeZero Γ))) =
      G.toStrictThreeCategory.idThree
        (G.toStrictThreeCategory.idTwo (G.toStrictThreeCategory.idOne a)) :=
  G.groupoidalData.compThreeZero_invThreeZero Γ

theorem invThreeZero_compThreeZero (G : StrictThreeGroupoid.{u, v, w, x})
    {a b : G.toStrictThreeCategory.Obj} {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    StrictThreeData.castThree G.toStrictThreeCategory.toStrictThreeData
        (G.invTwoZero_compTwoZero α) (G.invTwoZero_compTwoZero β)
        (StrictThreeData.castThreeOver G.toStrictThreeCategory.toStrictThreeData
          (G.invOne_comp f) (G.invOne_comp g)
          (G.toStrictThreeCategory.compThreeZero (G.invThreeZero Γ) Γ)) =
      G.toStrictThreeCategory.idThree
        (G.toStrictThreeCategory.idTwo (G.toStrictThreeCategory.idOne b)) :=
  G.groupoidalData.invThreeZero_compThreeZero Γ

/-- Recover the explicitly stored chosen groupoidal data. -/
abbrev toGroupoidalData (G : StrictThreeGroupoid.{u, v, w, x}) :
    StrictThreeCategory.GroupoidalData G.toStrictThreeCategory :=
  G.groupoidalData

end StrictThreeGroupoid

namespace StrictThreeCategory

/-- Bundle a strict 3-category with explicitly chosen groupoidal data. -/
def toGroupoid (C : StrictThreeCategory.{u, v, w, x})
    (D : GroupoidalData C) : StrictThreeGroupoid.{u, v, w, x} where
  toStrictThreeCategory := C
  groupoidalData := D

@[simp]
theorem toGroupoid_toStrictThreeCategory
    (C : StrictThreeCategory.{u, v, w, x})
    (D : GroupoidalData C) : (C.toGroupoid D).toStrictThreeCategory = C := rfl

@[simp]
theorem toGroupoid_toGroupoidalData
    (C : StrictThreeCategory.{u, v, w, x})
    (D : GroupoidalData C) : (C.toGroupoid D).groupoidalData = D := rfl

end StrictThreeCategory

namespace StrictThreeGroupoid

@[simp]
theorem toGroupoid_toStrictThreeCategory (G : StrictThreeGroupoid.{u, v, w, x}) :
    StrictThreeCategory.toGroupoid G.toStrictThreeCategory G.groupoidalData = G := by
  cases G
  rfl

end StrictThreeGroupoid

/-- Strict groupoid morphisms are ordinary strict 3-functors between the
underlying strict 3-categories, with no extra reverse data. -/
abbrev StrictThreeGroupoidFunctor
    (C : StrictThreeGroupoid.{u₁, v₁, w₁, x₁})
    (D : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}) :=
  StrictThreeFunctor C.toStrictThreeCategory D.toStrictThreeCategory

namespace StrictThreeGroupoid

/-- Uniqueness of the 1-cell reverse: any right reverse equals `invOne`. -/
theorem invOne_unique {G : StrictThreeGroupoid.{u, v, w, x}}
    {a b : G.toStrictThreeCategory.Obj}
    (f : G.toStrictThreeCategory.One a b)
    (g : G.toStrictThreeCategory.One b a)
    (hright : G.toStrictThreeCategory.compOne f g =
      G.toStrictThreeCategory.idOne a) :
    g = G.invOne f := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  exact StrictThreeCategory.invOne_unique f g hright

/-- A strict 3-functor preserves the chosen 1-cell reverse. -/
@[simp]
theorem map_invOne {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    (f : G.toStrictThreeCategory.One a b) :
    F.mapOne (G.invOne f) = H.invOne (F.mapOne f) := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  let : StrictThreeCategory.Groupoidal H.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal H.groupoidalData
  exact StrictThreeCategory.map_invOne F f

/-- Uniqueness of the vertical 2-cell reverse: any right reverse equals
`invTwoOne`. -/
theorem invTwoOne_unique {G : StrictThreeGroupoid.{u, v, w, x}}
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g)
    (β : G.toStrictThreeCategory.Two g f)
    (hright : G.toStrictThreeCategory.compTwoOne α β =
      G.toStrictThreeCategory.idTwo f) :
    β = G.invTwoOne α := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  exact StrictThreeCategory.invTwoOne_unique α β hright

/-- A strict 3-functor preserves the vertical 2-cell reverse. -/
@[simp]
theorem map_invTwoOne {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) :
    F.mapTwo (G.invTwoOne α) = H.invTwoOne (F.mapTwo α) := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  let : StrictThreeCategory.Groupoidal H.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal H.groupoidalData
  exact StrictThreeCategory.map_invTwoOne F α

/-- Uniqueness of the top 3-cell reverse: any right reverse equals
`invThreeTwo`. -/
theorem invThreeTwo_unique {G : StrictThreeGroupoid.{u, v, w, x}}
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β)
    (Δ : G.toStrictThreeCategory.Three β α)
    (hright : G.toStrictThreeCategory.compThreeTwo Γ Δ =
      G.toStrictThreeCategory.idThree α) :
    Δ = G.invThreeTwo Γ := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  exact StrictThreeCategory.invThreeTwo_unique Γ Δ hright

/-- A strict 3-functor preserves the top 3-cell reverse. -/
@[simp]
theorem map_invThreeTwo {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    F.mapThree (G.invThreeTwo Γ) = H.invThreeTwo (F.mapThree Γ) := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  let : StrictThreeCategory.Groupoidal H.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal H.groupoidalData
  exact StrictThreeCategory.map_invThreeTwo F Γ

/-- Uniqueness of the horizontal 2-cell reverse: any right horizontal inverse
equals `invTwoZero`, up to transport along the 1-cell reverse laws. -/
theorem invTwoZero_unique {G : StrictThreeGroupoid.{u, v, w, x}}
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g)
    (β : G.toStrictThreeCategory.Two (G.invOne f) (G.invOne g))
    (hright : StrictThreeData.castTwo G.toStrictThreeCategory.toStrictThreeData
        (G.compOne_invOne f) (G.compOne_invOne g)
        (G.toStrictThreeCategory.compTwoZero α β) =
      G.toStrictThreeCategory.idTwo (G.toStrictThreeCategory.idOne a)) :
    β = G.invTwoZero α := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  exact StrictThreeCategory.invTwoZero_unique α β hright

/-- A strict 3-functor preserves the horizontal 2-cell reverse, up to transport
along preservation of 1-cell reverses. -/
@[simp]
theorem map_invTwoZero {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    (α : G.toStrictThreeCategory.Two f g) :
    StrictThreeData.castTwo H.toStrictThreeCategory.toStrictThreeData
      (map_invOne F f) (map_invOne F g)
      (F.mapTwo (G.invTwoZero α)) =
    H.invTwoZero (F.mapTwo α) := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  let : StrictThreeCategory.Groupoidal H.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal H.groupoidalData
  exact StrictThreeCategory.map_invTwoZero F α

/-- Uniqueness of the middle 3-cell reverse: any right middle inverse equals
`invThreeOne`, up to transport along vertical 2-cell cancellation. -/
theorem invThreeOne_unique {G : StrictThreeGroupoid.{u, v, w, x}}
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β)
    (Δ : G.toStrictThreeCategory.Three (G.invTwoOne α) (G.invTwoOne β))
    (hright : StrictThreeData.castThree G.toStrictThreeCategory.toStrictThreeData
        (G.compTwoOne_invTwoOne α) (G.compTwoOne_invTwoOne β)
        (G.toStrictThreeCategory.compThreeOne Γ Δ) =
      G.toStrictThreeCategory.idThree (G.toStrictThreeCategory.idTwo f)) :
    Δ = G.invThreeOne Γ := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  exact StrictThreeCategory.invThreeOne_unique Γ Δ hright

/-- A strict 3-functor preserves the middle 3-cell reverse, up to transport
along preservation of vertical 2-cell reverses. -/
@[simp]
theorem map_invThreeOne {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    StrictThreeData.castThree H.toStrictThreeCategory.toStrictThreeData
      (map_invTwoOne F α) (map_invTwoOne F β)
      (F.mapThree (G.invThreeOne Γ)) =
    H.invThreeOne (F.mapThree Γ) := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  let : StrictThreeCategory.Groupoidal H.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal H.groupoidalData
  exact StrictThreeCategory.map_invThreeOne F Γ

/-- Uniqueness of the bottom 3-cell reverse: any right bottom inverse equals
`invThreeZero`, up to two-layer transport along the 1-cell reverse laws then
one-layer transport along horizontal 2-cell cancellation. -/
theorem invThreeZero_unique {G : StrictThreeGroupoid.{u, v, w, x}}
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β)
    (Δ : G.toStrictThreeCategory.Three (G.invTwoZero α) (G.invTwoZero β))
    (hright : StrictThreeData.castThree G.toStrictThreeCategory.toStrictThreeData
        (G.compTwoZero_invTwoZero α) (G.compTwoZero_invTwoZero β)
        (StrictThreeData.castThreeOver G.toStrictThreeCategory.toStrictThreeData
          (G.compOne_invOne f) (G.compOne_invOne g)
          (G.toStrictThreeCategory.compThreeZero Γ Δ)) =
      G.toStrictThreeCategory.idThree
        (G.toStrictThreeCategory.idTwo (G.toStrictThreeCategory.idOne a))) :
    Δ = G.invThreeZero Γ := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  exact StrictThreeCategory.invThreeZero_unique Γ Δ hright

/-- A strict 3-functor preserves the bottom 3-cell reverse, up to two-layer
transport along preservation of 1-cell reverses then one-layer transport along
preservation of horizontal 2-cell reverses. -/
@[simp]
theorem map_invThreeZero {G : StrictThreeGroupoid.{u₁, v₁, w₁, x₁}}
    {H : StrictThreeGroupoid.{u₂, v₂, w₂, x₂}}
    (F : StrictThreeFunctor G.toStrictThreeCategory H.toStrictThreeCategory)
    {a b : G.toStrictThreeCategory.Obj}
    {f g : G.toStrictThreeCategory.One a b}
    {α β : G.toStrictThreeCategory.Two f g}
    (Γ : G.toStrictThreeCategory.Three α β) :
    StrictThreeData.castThree H.toStrictThreeCategory.toStrictThreeData
      (map_invTwoZero F α) (map_invTwoZero F β)
      (StrictThreeData.castThreeOver H.toStrictThreeCategory.toStrictThreeData
        (map_invOne F f) (map_invOne F g)
        (F.mapThree (G.invThreeZero Γ))) =
    H.invThreeZero (F.mapThree Γ) := by
  let : StrictThreeCategory.Groupoidal G.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal G.groupoidalData
  let : StrictThreeCategory.Groupoidal H.toStrictThreeCategory :=
    StrictThreeCategory.GroupoidalData.toGroupoidal H.groupoidalData
  exact StrictThreeCategory.map_invThreeZero F Γ

end StrictThreeGroupoid

/-- The ordinary category of strict 3-groupoids and strict 3-functors. -/
instance : Category (StrictThreeGroupoid.{u, v, w, x}) where
  Hom C D := StrictThreeFunctor C.toStrictThreeCategory D.toStrictThreeCategory
  id C := StrictThreeFunctor.id C.toStrictThreeCategory
  comp F G := StrictThreeFunctor.comp F G
  id_comp F := by cases F; rfl
  comp_id F := by cases F; rfl
  assoc F G H := by cases F; cases G; cases H; rfl

namespace StrictThreeGroupoid

/-- Forgetful functor to strict 3-categories: forget the chosen reverses.

It is the identity on homs: both the groupoid category above and
`StrictThreeCategory` use `StrictThreeFunctor` between the underlying strict
3-categories, so no second morphism type is introduced. -/
def forget : StrictThreeGroupoid.{u, v, w, x} ⥤
    StrictThreeCategory.{u, v, w, x} where
  obj C := C.toStrictThreeCategory
  map F := F
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The forgetful functor is faithful: its action on each hom type is the
identity function. -/
instance : Functor.Faithful
    (forget : StrictThreeGroupoid.{u, v, w, x} ⥤
      StrictThreeCategory.{u, v, w, x}) where
  map_injective := fun h => h

/-- The forgetful functor is full: its action on each hom type is the identity
function, so every underlying strict 3-functor is already a groupoid morphism.
This uses one morphism type on both sides and claims no creation or reflection
of colimits, nor any cofibration property. -/
instance : Functor.Full
    (forget : StrictThreeGroupoid.{u, v, w, x} ⥤
      StrictThreeCategory.{u, v, w, x}) where
  map_surjective g := ⟨g, rfl⟩

end StrictThreeGroupoid

end CategoryTheory
