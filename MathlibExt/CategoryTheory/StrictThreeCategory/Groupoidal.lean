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

public import MathlibExt.CategoryTheory.StrictThreeCategory.Transport.Composition

/-!
# Groupoidal data on a strict 3-category

Six inverse operations and their cancellation laws on a strict 3-category.
This is reusable structure carried by a category, independently of the
bundled `StrictThreeGroupoid` compatibility layer.  The definitions are
adapted from `folk-left-properness-counterexamples` at commit
`cd69b24393e82be86af8cc4dc3429d31c202079b`.
-/

@[expose] public section

namespace CategoryTheory.StrictThreeCategory

universe u v w x

/-- Chosen inverse operations in every direction, with cancellation laws. -/
structure GroupoidalData (C : StrictThreeCategory.{u, v, w, x}) where
  /-- Reverse 1-cell: for `f : One a b`, `invOne f : One b a`. -/
  invOne {a b : C.Obj} :
    C.One a b → C.One b a
  /-- Reverse followed by the cell is the identity at the target. -/
  invOne_comp {a b : C.Obj}
    (f : C.One a b) :
    C.compOne (invOne f) f =
      C.idOne b
  /-- Cell followed by its reverse is the identity at the source. -/
  compOne_invOne {a b : C.Obj}
    (f : C.One a b) :
    C.compOne f (invOne f) =
      C.idOne a
  /-- Reverse 2-cell along its 1-boundary: for `α : Two f g`,
  `invTwoOne α : Two g f`. -/
  invTwoOne {a b : C.Obj}
    {f g : C.One a b} :
    C.Two f g → C.Two g f
  /-- Vertical cancellation: cell followed by its reverse is the identity. -/
  compTwoOne_invTwoOne {a b : C.Obj}
    {f g : C.One a b}
    (α : C.Two f g) :
    C.compTwoOne α (invTwoOne α) =
      C.idTwo f
  /-- Vertical cancellation the other way. -/
  invTwoOne_compTwoOne {a b : C.Obj}
    {f g : C.One a b}
    (α : C.Two f g) :
    C.compTwoOne (invTwoOne α) α =
      C.idTwo g
  /-- Reverse 2-cell along its 0-boundary: for `α : Two f g`,
  `invTwoZero α : Two (invOne f) (invOne g)`. -/
  invTwoZero {a b : C.Obj}
    {f g : C.One a b} :
    C.Two f g →
      C.Two (invOne f) (invOne g)
  /-- Horizontal cancellation on the source side, up to transport along the
  1-cell reverse laws. -/
  compTwoZero_invTwoZero {a b : C.Obj}
    {f g : C.One a b}
    (α : C.Two f g) :
    StrictThreeData.castTwo C.toStrictThreeData
        (compOne_invOne f) (compOne_invOne g)
        (C.compTwoZero α (invTwoZero α)) =
      C.idTwo (C.idOne a)
  /-- Horizontal cancellation on the target side, up to transport along the
  1-cell reverse laws. -/
  invTwoZero_compTwoZero {a b : C.Obj}
    {f g : C.One a b}
    (α : C.Two f g) :
    StrictThreeData.castTwo C.toStrictThreeData
        (invOne_comp f) (invOne_comp g)
        (C.compTwoZero (invTwoZero α) α) =
      C.idTwo (C.idOne b)
  /-- Reverse 3-cell along its 2-boundary: for `Γ : Three α β`,
  `invThreeTwo Γ : Three β α`. -/
  invThreeTwo {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g} :
    C.Three α β → C.Three β α
  /-- Top cancellation: cell followed by its reverse is the identity. -/
  compThreeTwo_invThreeTwo {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β) :
    C.compThreeTwo Γ (invThreeTwo Γ) =
      C.idThree α
  /-- Top cancellation the other way. -/
  invThreeTwo_compThreeTwo {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β) :
    C.compThreeTwo (invThreeTwo Γ) Γ =
      C.idThree β
  /-- Reverse 3-cell along its 1-boundary: for `Γ : Three α β`,
  `invThreeOne Γ : Three (invTwoOne α) (invTwoOne β)`. -/
  invThreeOne {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g} :
    C.Three α β →
      C.Three (invTwoOne α) (invTwoOne β)
  /-- Middle cancellation on the source side, up to transport along vertical
  2-cell cancellation. -/
  compThreeOne_invThreeOne {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (compTwoOne_invTwoOne α) (compTwoOne_invTwoOne β)
        (C.compThreeOne Γ (invThreeOne Γ)) =
      C.idThree (C.idTwo f)
  /-- Middle cancellation on the target side, up to transport along vertical
  2-cell cancellation. -/
  invThreeOne_compThreeOne {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (invTwoOne_compTwoOne α) (invTwoOne_compTwoOne β)
        (C.compThreeOne (invThreeOne Γ) Γ) =
      C.idThree (C.idTwo g)
  /-- Reverse 3-cell along its 0-boundary: for `Γ : Three α β`,
  `invThreeZero Γ : Three (invTwoZero α) (invTwoZero β)`. -/
  invThreeZero {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g} :
    C.Three α β →
      C.Three (invTwoZero α) (invTwoZero β)
  /-- Bottom cancellation on the source side: two-layer transport along the
  1-cell reverse laws, then one-layer transport along horizontal 2-cell
  cancellation. -/
  compThreeZero_invThreeZero {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (compTwoZero_invTwoZero α) (compTwoZero_invTwoZero β)
        (StrictThreeData.castThreeOver
          C.toStrictThreeData
          (compOne_invOne f) (compOne_invOne g)
          (C.compThreeZero Γ (invThreeZero Γ))) =
      C.idThree
        (C.idTwo (C.idOne a))
  /-- Bottom cancellation on the target side. -/
  invThreeZero_compThreeZero {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (invTwoZero_compTwoZero α) (invTwoZero_compTwoZero β)
        (StrictThreeData.castThreeOver
          C.toStrictThreeData
          (invOne_comp f) (invOne_comp g)
          (C.compThreeZero (invThreeZero Γ) Γ)) =
      C.idThree
        (C.idTwo (C.idOne b))

-- Terminating simp normal forms for the homogeneous reverse laws. The
-- heterogeneous laws (horizontal and middle/bottom cancellation) stay explicit.
attribute [simp] GroupoidalData.invOne_comp
  GroupoidalData.compOne_invOne
  GroupoidalData.compTwoOne_invTwoOne
  GroupoidalData.invTwoOne_compTwoOne
  GroupoidalData.compThreeTwo_invThreeTwo
  GroupoidalData.invThreeTwo_compThreeTwo

/-- Existence-only groupoidality.  This proposition records that chosen
groupoidal data exists but never selects a choice. -/
def IsGroupoidal (C : StrictThreeCategory.{u, v, w, x}) : Prop :=
  Nonempty (GroupoidalData C)

/-- Typeclass form used by constructions that operate on a strict
3-category known to have chosen groupoidal data. -/
class Groupoidal (C : StrictThreeCategory.{u, v, w, x}) where
  /-- The chosen inverse operations and cancellation laws. -/
  data : GroupoidalData C

/-- Install explicitly supplied groupoidal data as a local typeclass. -/
@[instance_reducible]
def GroupoidalData.toGroupoidal {C : StrictThreeCategory.{u, v, w, x}}
    (D : GroupoidalData C) : Groupoidal C := ⟨D⟩

/-- The chosen inverse of a 1-cell. -/
abbrev invOne (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} (f : C.One a b) : C.One b a :=
  (Groupoidal.data (C := C)).invOne f

/-- A chosen inverse followed by its 1-cell is the target identity. -/
theorem invOne_comp (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} (f : C.One a b) : C.compOne (C.invOne f) f = C.idOne b :=
  (Groupoidal.data (C := C)).invOne_comp f

/-- A 1-cell followed by its chosen inverse is the source identity. -/
theorem compOne_invOne (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} (f : C.One a b) : C.compOne f (C.invOne f) = C.idOne a :=
  (Groupoidal.data (C := C)).compOne_invOne f

/-- The chosen vertical inverse of a 2-cell. -/
abbrev invTwoOne (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) : C.Two g f :=
  (Groupoidal.data (C := C)).invTwoOne α

/-- A 2-cell followed vertically by its inverse is an identity. -/
theorem compTwoOne_invTwoOne
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    C.compTwoOne α (C.invTwoOne α) = C.idTwo f :=
  (Groupoidal.data (C := C)).compTwoOne_invTwoOne α

/-- A vertical inverse followed by its 2-cell is an identity. -/
theorem invTwoOne_compTwoOne
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    C.compTwoOne (C.invTwoOne α) α = C.idTwo g :=
  (Groupoidal.data (C := C)).invTwoOne_compTwoOne α

/-- The chosen horizontal inverse of a 2-cell. -/
abbrev invTwoZero (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    C.Two (C.invOne f) (C.invOne g) :=
  (Groupoidal.data (C := C)).invTwoZero α

/-- A 2-cell composed horizontally with its inverse cancels. -/
theorem compTwoZero_invTwoZero
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    StrictThreeData.castTwo C.toStrictThreeData
        (C.compOne_invOne f) (C.compOne_invOne g)
        (C.compTwoZero α (C.invTwoZero α)) = C.idTwo (C.idOne a) :=
  (Groupoidal.data (C := C)).compTwoZero_invTwoZero α

/-- A horizontal inverse composed with its 2-cell cancels. -/
theorem invTwoZero_compTwoZero
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    StrictThreeData.castTwo C.toStrictThreeData
        (C.invOne_comp f) (C.invOne_comp g)
        (C.compTwoZero (C.invTwoZero α) α) = C.idTwo (C.idOne b) :=
  (Groupoidal.data (C := C)).invTwoZero_compTwoZero α

/-- The chosen inverse of a 3-cell along its 2-boundary. -/
abbrev invThreeTwo (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) : C.Three β α :=
  (Groupoidal.data (C := C)).invThreeTwo Γ

/-- A 3-cell followed by its top-direction inverse is an identity. -/
theorem compThreeTwo_invThreeTwo
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    C.compThreeTwo Γ (C.invThreeTwo Γ) = C.idThree α :=
  (Groupoidal.data (C := C)).compThreeTwo_invThreeTwo Γ

/-- A top-direction inverse followed by its 3-cell is an identity. -/
theorem invThreeTwo_compThreeTwo
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    C.compThreeTwo (C.invThreeTwo Γ) Γ = C.idThree β :=
  (Groupoidal.data (C := C)).invThreeTwo_compThreeTwo Γ

/-- The chosen inverse of a 3-cell along its 1-boundary. -/
abbrev invThreeOne (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) : C.Three (C.invTwoOne α) (C.invTwoOne β) :=
  (Groupoidal.data (C := C)).invThreeOne Γ

/-- A 3-cell composed with its middle-direction inverse cancels. -/
theorem compThreeOne_invThreeOne
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (C.compTwoOne_invTwoOne α) (C.compTwoOne_invTwoOne β)
        (C.compThreeOne Γ (C.invThreeOne Γ)) = C.idThree (C.idTwo f) :=
  (Groupoidal.data (C := C)).compThreeOne_invThreeOne Γ

/-- A middle-direction inverse composed with its 3-cell cancels. -/
theorem invThreeOne_compThreeOne
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (C.invTwoOne_compTwoOne α) (C.invTwoOne_compTwoOne β)
        (C.compThreeOne (C.invThreeOne Γ) Γ) = C.idThree (C.idTwo g) :=
  (Groupoidal.data (C := C)).invThreeOne_compThreeOne Γ

/-- The chosen inverse of a 3-cell along its 0-boundary. -/
abbrev invThreeZero (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) : C.Three (C.invTwoZero α) (C.invTwoZero β) :=
  (Groupoidal.data (C := C)).invThreeZero Γ

/-- A 3-cell composed with its bottom-direction inverse cancels. -/
theorem compThreeZero_invThreeZero
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (C.compTwoZero_invTwoZero α) (C.compTwoZero_invTwoZero β)
        (StrictThreeData.castThreeOver C.toStrictThreeData
          (C.compOne_invOne f) (C.compOne_invOne g)
          (C.compThreeZero Γ (C.invThreeZero Γ))) =
      C.idThree (C.idTwo (C.idOne a)) :=
  (Groupoidal.data (C := C)).compThreeZero_invThreeZero Γ

/-- A bottom-direction inverse composed with its 3-cell cancels. -/
theorem invThreeZero_compThreeZero
    (C : StrictThreeCategory.{u, v, w, x}) [Groupoidal C]
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    StrictThreeData.castThree C.toStrictThreeData
        (C.invTwoZero_compTwoZero α) (C.invTwoZero_compTwoZero β)
        (StrictThreeData.castThreeOver C.toStrictThreeData
          (C.invOne_comp f) (C.invOne_comp g)
          (C.compThreeZero (C.invThreeZero Γ) Γ)) =
      C.idThree (C.idTwo (C.idOne b)) :=
  (Groupoidal.data (C := C)).invThreeZero_compThreeZero Γ

/-- Uniqueness of the 1-cell reverse: any right reverse equals `invOne`. -/
theorem invOne_unique {C : StrictThreeCategory.{u, v, w, x}} [Groupoidal C]
    {a b : C.Obj}
    (f : C.One a b)
    (g : C.One b a)
    (hright : C.compOne f g =
      C.idOne a) :
    g = C.invOne f := by
  calc g = C.compOne
          (C.idOne b) g :=
        (C.oneIdLeft g).symm
    _ = C.compOne
          (C.compOne (C.invOne f) f) g := by
        rw [C.invOne_comp f]
    _ = C.compOne (C.invOne f)
          (C.compOne f g) := by
        exact C.oneAssoc _ _ _
    _ = C.compOne (C.invOne f)
          (C.idOne a) := by
        rw [hright]
    _ = C.invOne f := C.oneIdRight _

/-- Uniqueness of the horizontal 2-cell reverse: any right horizontal inverse
equals `invTwoZero`, up to transport along the 1-cell reverse laws. -/
theorem invTwoZero_unique {C : StrictThreeCategory.{u, v, w, x}} [Groupoidal C]
    {a b : C.Obj}
    {f g : C.One a b}
    (α : C.Two f g)
    (β : C.Two (C.invOne f) (C.invOne g))
    (hright : StrictThreeData.castTwo C.toStrictThreeData
        (C.compOne_invOne f) (C.compOne_invOne g)
        (C.compTwoZero α β) =
      C.idTwo (C.idOne a)) :
    β = C.invTwoZero α := by
  calc β = StrictThreeData.castTwo C.toStrictThreeData
          (C.oneIdLeft (C.invOne f))
          (C.oneIdLeft (C.invOne g))
          (C.compTwoZero
            (C.idTwo
              (C.idOne b)) β) :=
        (C.twoZeroIdLeft β).symm
    _ = StrictThreeData.castTwo C.toStrictThreeData
          (C.oneIdLeft (C.invOne f))
          (C.oneIdLeft (C.invOne g))
          (C.compTwoZero
            (StrictThreeData.castTwo C.toStrictThreeData
              (C.invOne_comp f) (C.invOne_comp g)
              (C.compTwoZero (C.invTwoZero α) α)) β) := by
        rw [C.invTwoZero_compTwoZero α]
    _ = StrictThreeData.castTwo C.toStrictThreeData
          (C.oneIdRight (C.invOne f))
          (C.oneIdRight (C.invOne g))
          (C.compTwoZero (C.invTwoZero α)
            (StrictThreeData.castTwo C.toStrictThreeData
              (C.compOne_invOne f) (C.compOne_invOne g)
              (C.compTwoZero α β))) := by
        simp only [compTwoZero_cast_left,
          compTwoZero_cast_right,
          StrictThreeData.castTwo_castTwo]
        rw [← C.twoZeroAssoc,
          StrictThreeData.castTwo_castTwo]
    _ = StrictThreeData.castTwo C.toStrictThreeData
          (C.oneIdRight (C.invOne f))
          (C.oneIdRight (C.invOne g))
          (C.compTwoZero (C.invTwoZero α)
            (C.idTwo
              (C.idOne a))) := by
        rw [hright]
    _ = C.invTwoZero α :=
        C.twoZeroIdRight _

/-- Uniqueness of the bottom 3-cell reverse: any right bottom inverse equals
`invThreeZero`, up to two-layer transport along the 1-cell reverse laws then
one-layer transport along horizontal 2-cell cancellation. -/
theorem invThreeZero_unique {C : StrictThreeCategory.{u, v, w, x}} [Groupoidal C]
    {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β)
    (Δ : C.Three (C.invTwoZero α) (C.invTwoZero β))
    (hright : StrictThreeData.castThree C.toStrictThreeData
        (C.compTwoZero_invTwoZero α) (C.compTwoZero_invTwoZero β)
        (StrictThreeData.castThreeOver C.toStrictThreeData
          (C.compOne_invOne f) (C.compOne_invOne g)
          (C.compThreeZero Γ Δ)) =
      C.idThree
        (C.idTwo (C.idOne a))) :
    Δ = C.invThreeZero Γ := by
  calc Δ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoZeroIdLeft (C.invTwoZero α))
          (C.twoZeroIdLeft (C.invTwoZero β))
          (StrictThreeData.castThreeOver C.toStrictThreeData
            (C.oneIdLeft (C.invOne f))
            (C.oneIdLeft (C.invOne g))
            (C.compThreeZero
              (C.idThree
                (C.idTwo
                  (C.idOne b))) Δ)) :=
        (C.threeZeroIdLeft Δ).symm
    _ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoZeroIdLeft (C.invTwoZero α))
          (C.twoZeroIdLeft (C.invTwoZero β))
          (StrictThreeData.castThreeOver C.toStrictThreeData
            (C.oneIdLeft (C.invOne f))
            (C.oneIdLeft (C.invOne g))
            (C.compThreeZero
              (StrictThreeData.castThree C.toStrictThreeData
                (C.invTwoZero_compTwoZero α) (C.invTwoZero_compTwoZero β)
                (StrictThreeData.castThreeOver
                  C.toStrictThreeData
                  (C.invOne_comp f) (C.invOne_comp g)
                  (C.compThreeZero
                    (C.invThreeZero Γ) Γ))) Δ)) := by
        rw [C.invThreeZero_compThreeZero Γ]
    _ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoZeroIdRight (C.invTwoZero α))
          (C.twoZeroIdRight (C.invTwoZero β))
          (StrictThreeData.castThreeOver C.toStrictThreeData
            (C.oneIdRight (C.invOne f))
            (C.oneIdRight (C.invOne g))
            (C.compThreeZero (C.invThreeZero Γ)
              (StrictThreeData.castThree C.toStrictThreeData
                (C.compTwoZero_invTwoZero α) (C.compTwoZero_invTwoZero β)
                (StrictThreeData.castThreeOver
                  C.toStrictThreeData
                  (C.compOne_invOne f) (C.compOne_invOne g)
                  (C.compThreeZero Γ Δ))))) := by
        simp only [compThreeZero_cast_left,
          compThreeZero_cast_right,
          compThreeZero_castOver_left,
          compThreeZero_castOver_right,
          StrictThreeData.castThree_castThree,
          StrictThreeData.castThreeOver_castThree,
          StrictThreeData.castThreeOver_castThreeOver]
        rw [← C.threeZeroAssoc]
        simp only [StrictThreeData.castThreeOver_castThree,
          StrictThreeData.castThreeOver_castThreeOver,
          StrictThreeData.castThree_castThree]
    _ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoZeroIdRight (C.invTwoZero α))
          (C.twoZeroIdRight (C.invTwoZero β))
          (StrictThreeData.castThreeOver C.toStrictThreeData
            (C.oneIdRight (C.invOne f))
            (C.oneIdRight (C.invOne g))
            (C.compThreeZero (C.invThreeZero Γ)
              (C.idThree
                (C.idTwo
                  (C.idOne a))))) := by
        rw [hright]
    _ = C.invThreeZero Γ :=
        C.threeZeroIdRight _

/-- Uniqueness of the vertical 2-cell reverse: any right reverse equals
`invTwoOne`. -/
theorem invTwoOne_unique {C : StrictThreeCategory.{u, v, w, x}} [Groupoidal C]
    {a b : C.Obj}
    {f g : C.One a b}
    (α : C.Two f g)
    (β : C.Two g f)
    (hright : C.compTwoOne α β =
      C.idTwo f) :
    β = C.invTwoOne α := by
  calc β = C.compTwoOne
          (C.idTwo g) β :=
        (C.twoOneIdLeft β).symm
    _ = C.compTwoOne
          (C.compTwoOne (C.invTwoOne α) α) β := by
        rw [C.invTwoOne_compTwoOne α]
    _ = C.compTwoOne (C.invTwoOne α)
          (C.compTwoOne α β) := by
        exact C.twoOneAssoc _ _ _
    _ = C.compTwoOne (C.invTwoOne α)
          (C.idTwo f) := by
        rw [hright]
    _ = C.invTwoOne α := C.twoOneIdRight _

/-- Uniqueness of the top 3-cell reverse: any right reverse equals
`invThreeTwo`. -/
theorem invThreeTwo_unique {C : StrictThreeCategory.{u, v, w, x}} [Groupoidal C]
    {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β)
    (Δ : C.Three β α)
    (hright : C.compThreeTwo Γ Δ =
      C.idThree α) :
    Δ = C.invThreeTwo Γ := by
  calc Δ = C.compThreeTwo
          (C.idThree β) Δ :=
        (C.threeTwoIdLeft Δ).symm
    _ = C.compThreeTwo
          (C.compThreeTwo (C.invThreeTwo Γ) Γ) Δ := by
        rw [C.invThreeTwo_compThreeTwo Γ]
    _ = C.compThreeTwo (C.invThreeTwo Γ)
          (C.compThreeTwo Γ Δ) := by
        exact C.threeTwoAssoc _ _ _
    _ = C.compThreeTwo (C.invThreeTwo Γ)
          (C.idThree α) := by
        rw [hright]
    _ = C.invThreeTwo Γ := C.threeTwoIdRight _

/-- Uniqueness of the middle 3-cell reverse: any right middle inverse equals
`invThreeOne`, up to transport along vertical 2-cell cancellation. -/
theorem invThreeOne_unique {C : StrictThreeCategory.{u, v, w, x}} [Groupoidal C]
    {a b : C.Obj}
    {f g : C.One a b}
    {α β : C.Two f g}
    (Γ : C.Three α β)
    (Δ : C.Three (C.invTwoOne α) (C.invTwoOne β))
    (hright : StrictThreeData.castThree C.toStrictThreeData
        (C.compTwoOne_invTwoOne α) (C.compTwoOne_invTwoOne β)
        (C.compThreeOne Γ Δ) =
      C.idThree (C.idTwo f)) :
    Δ = C.invThreeOne Γ := by
  calc Δ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoOneIdLeft (C.invTwoOne α))
          (C.twoOneIdLeft (C.invTwoOne β))
          (C.compThreeOne
            (C.idThree
              (C.idTwo g)) Δ) :=
        (C.threeOneIdLeft Δ).symm
    _ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoOneIdLeft (C.invTwoOne α))
          (C.twoOneIdLeft (C.invTwoOne β))
          (C.compThreeOne
            (StrictThreeData.castThree C.toStrictThreeData
              (C.invTwoOne_compTwoOne α) (C.invTwoOne_compTwoOne β)
              (C.compThreeOne (C.invThreeOne Γ) Γ)) Δ) := by
        rw [C.invThreeOne_compThreeOne Γ]
    _ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoOneIdRight (C.invTwoOne α))
          (C.twoOneIdRight (C.invTwoOne β))
          (C.compThreeOne (C.invThreeOne Γ)
            (StrictThreeData.castThree C.toStrictThreeData
              (C.compTwoOne_invTwoOne α) (C.compTwoOne_invTwoOne β)
              (C.compThreeOne Γ Δ))) := by
        simp only [compThreeOne_cast_left,
          compThreeOne_cast_right,
          StrictThreeData.castThree_castThree]
        rw [← C.threeOneAssoc,
          StrictThreeData.castThree_castThree]
    _ = StrictThreeData.castThree C.toStrictThreeData
          (C.twoOneIdRight (C.invTwoOne α))
          (C.twoOneIdRight (C.invTwoOne β))
          (C.compThreeOne (C.invThreeOne Γ)
            (C.idThree
              (C.idTwo f))) := by
        rw [hright]
    _ = C.invThreeOne Γ :=
        C.threeOneIdRight _


universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

/-- A strict 3-functor preserves the chosen 1-cell reverse. -/
@[simp]
theorem map_invOne {G : StrictThreeCategory.{u₁, v₁, w₁, x₁}} [Groupoidal G]
    {H : StrictThreeCategory.{u₂, v₂, w₂, x₂}} [Groupoidal H]
    (F : StrictThreeFunctor G H)
    {a b : G.Obj}
    (f : G.One a b) :
    F.mapOne (G.invOne f) = H.invOne (F.mapOne f) := by
  have hright : H.compOne
      (F.mapOne f) (F.mapOne (G.invOne f)) =
      H.idOne (F.mapObj a) := by
    rw [← F.mapCompOne]
    rw [G.compOne_invOne f]
    rw [F.mapIdOne]
  exact H.invOne_unique (F.mapOne f) (F.mapOne (G.invOne f)) hright

/-- A strict 3-functor preserves the vertical 2-cell reverse. -/
@[simp]
theorem map_invTwoOne {G : StrictThreeCategory.{u₁, v₁, w₁, x₁}} [Groupoidal G]
    {H : StrictThreeCategory.{u₂, v₂, w₂, x₂}} [Groupoidal H]
    (F : StrictThreeFunctor G H)
    {a b : G.Obj}
    {f g : G.One a b}
    (α : G.Two f g) :
    F.mapTwo (G.invTwoOne α) = H.invTwoOne (F.mapTwo α) := by
  have hright : H.compTwoOne
      (F.mapTwo α) (F.mapTwo (G.invTwoOne α)) =
      H.idTwo (F.mapOne f) := by
    rw [← F.mapCompTwoOne]
    rw [G.compTwoOne_invTwoOne α]
    rw [F.mapIdTwo]
  exact H.invTwoOne_unique (F.mapTwo α)
    (F.mapTwo (G.invTwoOne α)) hright

/-- A strict 3-functor preserves the top 3-cell reverse. -/
@[simp]
theorem map_invThreeTwo {G : StrictThreeCategory.{u₁, v₁, w₁, x₁}} [Groupoidal G]
    {H : StrictThreeCategory.{u₂, v₂, w₂, x₂}} [Groupoidal H]
    (F : StrictThreeFunctor G H)
    {a b : G.Obj}
    {f g : G.One a b}
    {α β : G.Two f g}
    (Γ : G.Three α β) :
    F.mapThree (G.invThreeTwo Γ) = H.invThreeTwo (F.mapThree Γ) := by
  have hright : H.compThreeTwo
      (F.mapThree Γ) (F.mapThree (G.invThreeTwo Γ)) =
      H.idThree (F.mapTwo α) := by
    rw [← F.mapCompThreeTwo]
    rw [G.compThreeTwo_invThreeTwo Γ]
    rw [F.mapIdThree]
  exact H.invThreeTwo_unique (F.mapThree Γ)
    (F.mapThree (G.invThreeTwo Γ)) hright

/-- A strict 3-functor preserves the horizontal 2-cell reverse, up to transport
along preservation of 1-cell reverses. -/
@[simp]
theorem map_invTwoZero {G : StrictThreeCategory.{u₁, v₁, w₁, x₁}} [Groupoidal G]
    {H : StrictThreeCategory.{u₂, v₂, w₂, x₂}} [Groupoidal H]
    (F : StrictThreeFunctor G H)
    {a b : G.Obj}
    {f g : G.One a b}
    (α : G.Two f g) :
    StrictThreeData.castTwo H.toStrictThreeData
      (map_invOne F f) (map_invOne F g)
      (F.mapTwo (G.invTwoZero α)) =
    H.invTwoZero (F.mapTwo α) := by
  have hright : StrictThreeData.castTwo H.toStrictThreeData
        (H.compOne_invOne (F.mapOne f)) (H.compOne_invOne (F.mapOne g))
        (H.compTwoZero (F.mapTwo α)
          (StrictThreeData.castTwo H.toStrictThreeData
            (map_invOne F f) (map_invOne F g)
            (F.mapTwo (G.invTwoZero α)))) =
      H.idTwo
        (H.idOne (F.mapObj a)) := by
    have hsrc := G.compTwoZero_invTwoZero α
    have hmap := congrArg F.mapTwo hsrc
    have hmap' := congrArg
      (fun X => StrictThreeData.castTwo H.toStrictThreeData
        (F.mapIdOne a) (F.mapIdOne a) X) hmap
    simpa only [F.mapCastTwo, F.mapCompTwoZero, F.mapIdTwo, F.mapIdOne,
      F.mapCompOne, map_invOne, compTwoZero_cast_left, compTwoZero_cast_right,
      StrictThreeData.castTwo_castTwo, StrictThreeData.castTwo_idTwo,
      G.compOne_invOne, H.compOne_invOne] using hmap'
  exact H.invTwoZero_unique (F.mapTwo α)
    (StrictThreeData.castTwo H.toStrictThreeData
      (map_invOne F f) (map_invOne F g)
      (F.mapTwo (G.invTwoZero α))) hright

/-- A strict 3-functor preserves the middle 3-cell reverse, up to transport
along preservation of vertical 2-cell reverses. -/
@[simp]
theorem map_invThreeOne {G : StrictThreeCategory.{u₁, v₁, w₁, x₁}} [Groupoidal G]
    {H : StrictThreeCategory.{u₂, v₂, w₂, x₂}} [Groupoidal H]
    (F : StrictThreeFunctor G H)
    {a b : G.Obj}
    {f g : G.One a b}
    {α β : G.Two f g}
    (Γ : G.Three α β) :
    StrictThreeData.castThree H.toStrictThreeData
      (map_invTwoOne F α) (map_invTwoOne F β)
      (F.mapThree (G.invThreeOne Γ)) =
    H.invThreeOne (F.mapThree Γ) := by
  have hright : StrictThreeData.castThree H.toStrictThreeData
        (H.compTwoOne_invTwoOne (F.mapTwo α))
        (H.compTwoOne_invTwoOne (F.mapTwo β))
        (H.compThreeOne (F.mapThree Γ)
          (StrictThreeData.castThree H.toStrictThreeData
            (map_invTwoOne F α) (map_invTwoOne F β)
            (F.mapThree (G.invThreeOne Γ)))) =
      H.idThree
        (H.idTwo (F.mapOne f)) := by
    have hsrc := G.compThreeOne_invThreeOne Γ
    have hmap := congrArg F.mapThree hsrc
    have hmap' := congrArg
      (fun X => StrictThreeData.castThree H.toStrictThreeData
        (F.mapIdTwo f) (F.mapIdTwo f) X) hmap
    simpa only [F.mapCastThree, F.mapCompThreeOne, F.mapIdThree, F.mapIdTwo,
      F.mapCompTwoOne, map_invTwoOne, compThreeOne_cast_left,
      compThreeOne_cast_right, StrictThreeData.castThree_castThree,
      StrictThreeData.castThree_idThree, G.compTwoOne_invTwoOne,
      H.compTwoOne_invTwoOne] using hmap'
  exact H.invThreeOne_unique (F.mapThree Γ)
    (StrictThreeData.castThree H.toStrictThreeData
      (map_invTwoOne F α) (map_invTwoOne F β)
      (F.mapThree (G.invThreeOne Γ))) hright

/-- A strict 3-functor preserves the bottom 3-cell reverse, up to two-layer
transport along preservation of 1-cell reverses then one-layer transport along
preservation of horizontal 2-cell reverses. -/
@[simp]
theorem map_invThreeZero {G : StrictThreeCategory.{u₁, v₁, w₁, x₁}} [Groupoidal G]
    {H : StrictThreeCategory.{u₂, v₂, w₂, x₂}} [Groupoidal H]
    (F : StrictThreeFunctor G H)
    {a b : G.Obj}
    {f g : G.One a b}
    {α β : G.Two f g}
    (Γ : G.Three α β) :
    StrictThreeData.castThree H.toStrictThreeData
      (map_invTwoZero F α) (map_invTwoZero F β)
      (StrictThreeData.castThreeOver H.toStrictThreeData
        (map_invOne F f) (map_invOne F g)
        (F.mapThree (G.invThreeZero Γ))) =
    H.invThreeZero (F.mapThree Γ) := by
  have hright : StrictThreeData.castThree H.toStrictThreeData
        (H.compTwoZero_invTwoZero (F.mapTwo α))
        (H.compTwoZero_invTwoZero (F.mapTwo β))
        (StrictThreeData.castThreeOver H.toStrictThreeData
          (H.compOne_invOne (F.mapOne f)) (H.compOne_invOne (F.mapOne g))
          (H.compThreeZero (F.mapThree Γ)
            (StrictThreeData.castThree H.toStrictThreeData
              (map_invTwoZero F α) (map_invTwoZero F β)
              (StrictThreeData.castThreeOver
                H.toStrictThreeData
                (map_invOne F f) (map_invOne F g)
                (F.mapThree (G.invThreeZero Γ)))))) =
      H.idThree
        (H.idTwo
          (H.idOne (F.mapObj a))) := by
    have hsrc := G.compThreeZero_invThreeZero Γ
    have hmap := congrArg F.mapThree hsrc
    have q1 : F.mapOne (G.idOne a) =
        H.idOne (F.mapObj a) := F.mapIdOne a
    have hid : StrictThreeData.castTwo H.toStrictThreeData
        q1 q1
        (F.mapTwo (G.idTwo
          (G.idOne a))) =
        H.idTwo
          (H.idOne (F.mapObj a)) := by
      have h1 := congrArg
        (fun X => StrictThreeData.castTwo
          H.toStrictThreeData q1 q1 X)
        (F.mapIdTwo (G.idOne a))
      simpa only [StrictThreeData.castTwo_idTwo] using h1
    have hmap' := congrArg
      (fun X => StrictThreeData.castThree H.toStrictThreeData
        hid hid (StrictThreeData.castThreeOver
          H.toStrictThreeData q1 q1 X)) hmap
    simpa only [F.mapCastThree, F.mapCastThreeOver, F.mapCompThreeZero,
      F.mapIdThree, F.mapIdTwo, F.mapIdOne, F.mapCompTwoZero, F.mapCompOne,
      map_invTwoZero, map_invOne, compThreeZero_cast_left,
      compThreeZero_cast_right, compThreeZero_castOver_left,
      compThreeZero_castOver_right, StrictThreeData.castThree_castThree,
      StrictThreeData.castThree_idThree,
      StrictThreeData.castThreeOver_idThree,
      StrictThreeData.castThree_castThreeOver_rfl,
      StrictThreeData.castThreeOver_castThree,
      StrictThreeData.castThreeOver_castThreeOver,
      StrictThreeData.castTwo_castTwo, G.compTwoZero_invTwoZero,
      H.compTwoZero_invTwoZero, G.compOne_invOne, H.compOne_invOne] using hmap'
  exact H.invThreeZero_unique (F.mapThree Γ)
    (StrictThreeData.castThree H.toStrictThreeData
      (map_invTwoZero F α) (map_invTwoZero F β)
      (StrictThreeData.castThreeOver H.toStrictThreeData
        (map_invOne F f) (map_invOne F g)
        (F.mapThree (G.invThreeZero Γ)))) hright

end CategoryTheory.StrictThreeCategory
