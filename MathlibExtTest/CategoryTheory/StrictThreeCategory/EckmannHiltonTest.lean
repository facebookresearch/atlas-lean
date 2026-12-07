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

public import MathlibExt.CategoryTheory.StrictThreeCategory.EckmannHilton

/-!
# Generic Eckmann--Hilton consumer test

Direct clients for both generic strict Eckmann--Hilton signatures plus a small
one-object/one-1-cell strict 3-category with `Bool` 2-cells and `Bool` 3-cells,
identity `false`, and xor compositions. All two- and three-dimensional laws are
proved by explicit Boolean case analysis. Both carriers contain distinct values,
and the generic comparison and commutativity theorems are exercised on distinct
identity-boundary loops.
-/

namespace CategoryTheory.StrictThreeCategory.EckmannHiltonTest

open CategoryTheory

-- Generic comparison client: vertical composition equals horizontal composition
-- transported back along `oneIdLeft`. Catches signature drift that drops the
-- explicit `castTwo`, swaps `compTwoOne`/`compTwoZero`, or changes witnesses.
example (C : StrictThreeCategory) {a : C.Obj}
    (s t : C.Two (C.idOne a) (C.idOne a)) :
    C.compTwoOne s t =
      C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero s t) :=
  StrictThreeCategory.eckmannHilton_compare C s t

-- Generic commutativity client: vertical composition commutes on
-- identity-boundary loops. Catches swapped arguments or weakened statement.
example (C : StrictThreeCategory) {a : C.Obj}
    (s t : C.Two (C.idOne a) (C.idOne a)) :
    C.compTwoOne s t = C.compTwoOne t s :=
  StrictThreeCategory.eckmannHilton_comm C s t

/-- One-object, one-1-cell strict 3-category with `Bool` 2-cells and `Bool`
3-cells. Identity 2- and 3-cells are `false`; every 2- and 3-dimensional
composition is xor. Every law is proved by honest case analysis on the `Bool`
payloads. -/
@[expose]
public def XorFixture : StrictThreeCategory.{0, 0, 0, 0} where
  Obj := Unit
  One _ _ := Unit
  Two _ _ := Bool
  Three _ _ := Bool
  idOne _ := ()
  compOne _ _ := ()
  idTwo _ := false
  compTwoZero α β := α.xor β
  compTwoOne α β := α.xor β
  idThree _ := false
  compThreeZero Γ Δ := Γ.xor Δ
  compThreeOne Γ Δ := Γ.xor Δ
  compThreeTwo Γ Δ := Γ.xor Δ
  oneAssoc _ _ _ := rfl
  oneIdLeft _ := rfl
  oneIdRight _ := rfl
  twoOneAssoc α β γ := by cases α <;> cases β <;> cases γ <;> rfl
  twoOneIdLeft α := by cases α <;> rfl
  twoOneIdRight α := by cases α <;> rfl
  twoZeroAssoc α β γ := by cases α <;> cases β <;> cases γ <;> rfl
  twoZeroId := rfl
  twoZeroIdLeft α := by cases α <;> rfl
  twoZeroIdRight α := by cases α <;> rfl
  interchangeTwo α β γ δ := by
    cases α <;> cases β <;> cases γ <;> cases δ <;> rfl
  threeTwoAssoc Γ Δ Ε := by cases Γ <;> cases Δ <;> cases Ε <;> rfl
  threeTwoIdLeft Γ := by cases Γ <;> rfl
  threeTwoIdRight Γ := by cases Γ <;> rfl
  threeOneAssoc := by
    intro a b f g h k α β γ δ ε ζ Γ Δ Ε
    cases a; cases b; cases f; cases g; cases h; cases k
    cases α <;> cases β <;> cases γ <;> cases δ <;> cases ε <;> cases ζ <;>
      cases Γ <;> cases Δ <;> cases Ε <;> rfl
  threeOneIdLeft := by
    intro a b g h γ δ Δ
    cases a; cases b; cases g; cases h
    cases γ <;> cases δ <;> cases Δ <;> rfl
  threeOneIdRight := by
    intro a b f g α β Γ
    cases a; cases b; cases f; cases g
    cases α <;> cases β <;> cases Γ <;> rfl
  threeOneId _ _ := rfl
  threeZeroAssoc := by
    intro a b c d f g h k l m α β γ δ ε ζ Γ Δ Ε
    cases a; cases b; cases c; cases d
    cases f; cases g; cases h; cases k; cases l; cases m
    cases α <;> cases β <;> cases γ <;> cases δ <;> cases ε <;> cases ζ <;>
      cases Γ <;> cases Δ <;> cases Ε <;> rfl
  threeZeroIdLeft := by
    intro a c f g α β Γ
    cases a; cases c; cases f; cases g
    cases α <;> cases β <;> cases Γ <;> rfl
  threeZeroIdRight := by
    intro a c f g α β Γ
    cases a; cases c; cases f; cases g
    cases α <;> cases β <;> cases Γ <;> rfl
  threeZeroId _ _ := rfl
  interchangeThreeOneTwo Γ Δ Γ' Δ' := by
    cases Γ <;> cases Δ <;> cases Γ' <;> cases Δ' <;> rfl
  interchangeThreeZeroTwo Γ Δ Ε Ζ := by
    cases Γ <;> cases Δ <;> cases Ε <;> cases Ζ <;> rfl
  interchangeThreeZeroOne := by
    intro a b c f g g' h k k' α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ Γ₁ Δ₁ Γ₂ Δ₂
    cases a; cases b; cases c
    cases f; cases g; cases g'; cases h; cases k; cases k'
    cases α₁ <;> cases β₁ <;> cases γ₁ <;> cases δ₁ <;>
      cases α₂ <;> cases β₂ <;> cases γ₂ <;> cases δ₂ <;>
      cases Γ₁ <;> cases Δ₁ <;> cases Γ₂ <;> cases Δ₂ <;> rfl

-- Two distinct identity-boundary 2-cells: `false` differs from `true`.
example : (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())) ≠ true := by
  decide

-- Two distinct 3-cells over identical 2-cell boundaries.
example : (false : XorFixture.Three (a := ()) (b := ()) (f := ()) (g := ())
    false false) ≠ true := by decide

-- The 2-cell carrier is not a subsingleton.
example : ¬ Subsingleton (XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())) := by
  intro h
  have heq :
      (false : XorFixture.Two (a := ()) (b := ()) (f := ()) (g := ())) = true :=
    h.elim _ _
  exact absurd heq (by decide)

-- The 3-cell carrier is not a subsingleton.
example : ¬ Subsingleton (XorFixture.Three (a := ()) (b := ()) (f := ())
    (g := ()) false false) := by
  intro h
  have heq : (false : XorFixture.Three (a := ()) (b := ()) (f := ())
    (g := ()) false false) = true := h.elim _ _
  exact absurd heq (by decide)

-- Comparison theorem exercised on distinct identity-boundary loops.
example : XorFixture.compTwoOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
      true false =
    XorFixture.castTwo (a := ()) (b := ()) (f := ()) (f' := ()) (g := ()) (g' := ())
      (XorFixture.oneIdLeft (a := ()) (b := ()) (XorFixture.idOne ()))
      (XorFixture.oneIdLeft (a := ()) (b := ()) (XorFixture.idOne ()))
      (XorFixture.compTwoZero (a := ()) (b := ()) (c := ()) (f := ()) (g := ())
        (h := ()) (k := ()) true false) :=
  StrictThreeCategory.eckmannHilton_compare XorFixture (a := ()) true false

-- Commutativity theorem exercised on distinct identity-boundary loops.
example : XorFixture.compTwoOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
      true false =
    XorFixture.compTwoOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
      false true :=
  StrictThreeCategory.eckmannHilton_comm XorFixture (a := ()) true false

-- Concrete xor value on distinct 2-cells: `true xor false = true`.
example : XorFixture.compTwoOne (a := ()) (b := ()) (f := ()) (g := ()) (h := ())
    true false = true := rfl

-- Concrete xor value on distinct 3-cells: `true xor false = true`.
example : XorFixture.compThreeTwo (a := ()) (b := ()) (f := ()) (g := ())
    (α := false) (β := false) (γ := false) true false = true := rfl

end CategoryTheory.StrictThreeCategory.EckmannHiltonTest
