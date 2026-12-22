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

public import Mathlib.CategoryTheory.Category.Basic

/-!
# Strict globular 3-categories

Minimal reusable core for the strict `3Cat` left-properness project (Release I):
small strict globular 3-categories with indexed 2- and 3-cell families,
identities and strictly associative and unital compositions at every level,
all interchange laws, strict 3-functors with identities and composition, and
the ordinary category of strict 3-categories.

Composition is written in diagrammatic order: in `compOne f g` the cell `f`
comes first and `g` second. Globularity holds by typing: a 2-cell
`α : Two f g` has source `f` and target `g` by its type, and a 3-cell
`Γ : Three α β` has source `α` and target `β` by its type, so no separate
source, target, or globularity fields are needed.

Most laws are homogeneous equations. Associativity and units of
0-composition at dimensions two and three relate cells whose boundary 1-cells
associate differently, hence live in different (but canonically identified)
types. These unavoidable dependent transports are isolated behind the
documented helpers `StrictThreeData.castTwo`, `StrictThreeData.castThree`,
and `StrictThreeData.castThreeOver`, together with simp lemmas; strict
3-functor preservation of transverse compositions uses the same helpers in
the target.

This core avoids the weak `Tricategory` API on purpose: strict equations
appear as propositional equalities between cells, not as coherence data.
-/

@[expose] public section

namespace CategoryTheory

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

/-- Raw cell data of a strict globular 3-category: indexed families of 1-,
2-, and 3-cells with identities and all dimension-valid compositions.
The strict laws live in `StrictThreeCategory`, which extends this structure,
so that the transport helpers below can be defined before the laws that use
them. -/
structure StrictThreeData where
  /-- Objects (0-cells). -/
  Obj : Type u
  /-- 1-cells `f : One a b` directed from `a` to `b`. -/
  One (a b : Obj) : Type v
  /-- 2-cells `α : Two f g` between parallel 1-cells; source and target hold
  by typing. -/
  Two {a b : Obj} (f g : One a b) : Type w
  /-- 3-cells `Γ : Three α β` between parallel 2-cells; source and target
  hold by typing. -/
  Three {a b : Obj} {f g : One a b} (α β : Two f g) : Type x
  /-- Identity 1-cell on an object. -/
  idOne (a : Obj) : One a a
  /-- 0-composition of 1-cells, diagrammatic order: first `f`, then `g`. -/
  compOne {a b c : Obj} (f : One a b) (g : One b c) : One a c
  /-- Identity 2-cell on a 1-cell. -/
  idTwo {a b : Obj} (f : One a b) : Two f f
  /-- 0-composition (horizontal) of 2-cells along a shared 0-boundary. -/
  compTwoZero {a b c : Obj} {f g : One a b} {h k : One b c} :
    Two f g → Two h k → Two (compOne f h) (compOne g k)
  /-- 1-composition (vertical) of 2-cells along a shared 1-cell. -/
  compTwoOne {a b : Obj} {f g h : One a b} :
    Two f g → Two g h → Two f h
  /-- Identity 3-cell on a 2-cell. -/
  idThree {a b : Obj} {f g : One a b} (α : Two f g) : Three α α
  /-- 0-composition of 3-cells along a shared 0-boundary. -/
  compThreeZero {a b c : Obj} {f g : One a b} {h k : One b c}
    {α β : Two f g} {γ δ : Two h k} :
    Three α β → Three γ δ → Three (compTwoZero α γ) (compTwoZero β δ)
  /-- 1-composition of 3-cells along a shared 1-cell. -/
  compThreeOne {a b : Obj} {f g h : One a b}
    {α β : Two f g} {γ δ : Two g h} :
    Three α β → Three γ δ → Three (compTwoOne α γ) (compTwoOne β δ)
  /-- 2-composition of 3-cells along a shared 2-cell. -/
  compThreeTwo {a b : Obj} {f g : One a b} {α β γ : Two f g} :
    Three α β → Three β γ → Three α γ

namespace StrictThreeData

/-- Transport a 2-cell along equalities of its boundary 1-cells. This is the
single primitive behind every heterogeneous strict law: 0-composition of
2-cells is a congruence, so associating the boundary 1-cells differently
changes the type of a composite 2-cell. -/
def castTwo (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    (α : C.Two f g) : C.Two f' g' := by
  subst hf
  subst hg
  exact α

/-- Transport a 3-cell along equalities of its boundary 2-cells. -/
def castThree (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f g : C.One a b} {α α' β β' : C.Two f g}
    (hα : α = α') (hβ : β = β') (Γ : C.Three α β) : C.Three α' β' := by
  subst hα
  subst hβ
  exact Γ

/-- Transport a 3-cell along equalities of the underlying 1-cell boundaries,
pushing the transport through both cell layers. This handles the level-0
laws at dimension three, whose witnesses (for example 1-cell associativity)
live two layers down. -/
def castThreeOver (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α β : C.Two f g} (Γ : C.Three α β) :
    C.Three (C.castTwo hf hg α) (C.castTwo hf hg β) := by
  subst hf
  subst hg
  exact Γ

/-- Transporting along reflexivities does nothing. -/
@[simp]
theorem castTwo_rfl (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f g : C.One a b} (α : C.Two f g) :
    C.castTwo rfl rfl α = α := rfl

/-- Transporting along reflexivities does nothing. -/
@[simp]
theorem castThree_rfl (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f g : C.One a b} {α β : C.Two f g} (Γ : C.Three α β) :
    C.castThree rfl rfl Γ = Γ := rfl

/-- Transporting along reflexivities does nothing. -/
@[simp]
theorem castThreeOver_rfl (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f g : C.One a b} {α β : C.Two f g} (Γ : C.Three α β) :
    C.castThreeOver rfl rfl Γ = Γ := rfl

/-- Successive 2-cell transports compose. -/
@[simp]
theorem castTwo_castTwo (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f f' f'' g g' g'' : C.One a b}
    (hf₁ : f = f') (hg₁ : g = g') (hf₂ : f' = f'') (hg₂ : g' = g'')
    (α : C.Two f g) :
    C.castTwo hf₂ hg₂ (C.castTwo hf₁ hg₁ α)
      = C.castTwo (hf₁.trans hf₂) (hg₁.trans hg₂) α := by
  subst hf₁
  subst hg₁
  subst hf₂
  subst hg₂
  rfl

/-- Successive 3-cell transports compose. -/
@[simp]
theorem castThree_castThree (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f g : C.One a b} {α α' α'' β β' β'' : C.Two f g}
    (hα₁ : α = α') (hβ₁ : β = β') (hα₂ : α' = α'') (hβ₂ : β' = β'')
    (Γ : C.Three α β) :
    C.castThree hα₂ hβ₂ (C.castThree hα₁ hβ₁ Γ)
      = C.castThree (hα₁.trans hα₂) (hβ₁.trans hβ₂) Γ := by
  subst hα₁
  subst hβ₁
  subst hα₂
  subst hβ₂
  rfl

/-- Transporting an identity 2-cell gives the identity 2-cell. -/
@[simp]
theorem castTwo_idTwo (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f f' : C.One a b} (hf : f = f') :
    C.castTwo hf hf (C.idTwo f) = C.idTwo f' := by
  subst hf
  rfl

/-- Transporting an identity 3-cell gives the identity 3-cell. -/
@[simp]
theorem castThree_idThree (C : StrictThreeData.{u, v, w, x}) {a b : C.Obj}
    {f g : C.One a b} {α α' : C.Two f g} (hα : α = α') :
    C.castThree hα hα (C.idThree α) = C.idThree α' := by
  subst hα
  rfl

/-- Transporting an identity 3-cell through both layers gives the identity
3-cell on the transported 2-cell. -/
@[simp]
theorem castThreeOver_idThree (C : StrictThreeData.{u, v, w, x})
    {a b : C.Obj} {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α : C.Two f g} :
    C.castThreeOver hf hg (C.idThree α) = C.idThree (C.castTwo hf hg α) := by
  subst hf
  subst hg
  rfl

/-- A two-layer transport followed by a one-layer transport is a one-layer
transport of a two-layer transport. -/
@[simp]
theorem castThree_castThreeOver_rfl (C : StrictThreeData.{u, v, w, x})
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    C.castThree rfl rfl (C.castThreeOver rfl rfl Γ) = Γ := rfl

/-- A two-layer transport pushed past a one-layer transport. -/
theorem castThreeOver_castThree (C : StrictThreeData.{u, v, w, x})
    {a b : C.Obj} {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α α' β β' : C.Two f g} (hα : α = α') (hβ : β = β')
    (Γ : C.Three α β) :
    C.castThreeOver hf hg (C.castThree hα hβ Γ)
      = C.castThree (congrArg (C.castTwo hf hg) hα)
          (congrArg (C.castTwo hf hg) hβ) (C.castThreeOver hf hg Γ) := by
  subst hf
  subst hg
  subst hα
  subst hβ
  rfl

/-- Successive two-layer transports compose, up to one-layer transports of
the composed boundary proofs. -/
theorem castThreeOver_castThreeOver (C : StrictThreeData.{u, v, w, x})
    {a b : C.Obj} {f f' f'' g g' g'' : C.One a b}
    (hf₁ : f = f') (hg₁ : g = g') (hf₂ : f' = f'') (hg₂ : g' = g'')
    {α β : C.Two f g} (Γ : C.Three α β) :
    C.castThreeOver hf₂ hg₂ (C.castThreeOver hf₁ hg₁ Γ)
      = C.castThree (C.castTwo_castTwo hf₁ hg₁ hf₂ hg₂ α).symm
          (C.castTwo_castTwo hf₁ hg₁ hf₂ hg₂ β).symm
          (C.castThreeOver (hf₁.trans hf₂) (hg₁.trans hg₂) Γ) := by
  subst hf₁
  subst hg₁
  subst hf₂
  subst hg₂
  rfl

end StrictThreeData

open StrictThreeData

/-- Strict associativity, unit, and interchange laws for the cell data in
`StrictThreeData`. Homogeneous laws are plain equations; the heterogeneous
0-composition laws use the transport helpers, with witnesses taken from the
strict laws one dimension down. -/
structure StrictThreeCategory extends StrictThreeData.{u, v, w, x} where
  /-- 0-composition of 1-cells is strictly associative. -/
  oneAssoc {a b c d : toStrictThreeData.Obj}
    (f : toStrictThreeData.One a b) (g : toStrictThreeData.One b c)
    (h : toStrictThreeData.One c d) :
    toStrictThreeData.compOne (toStrictThreeData.compOne f g) h
      = toStrictThreeData.compOne f (toStrictThreeData.compOne g h)
  /-- Identity 1-cells are strict left units for 0-composition. -/
  oneIdLeft {a b : toStrictThreeData.Obj} (f : toStrictThreeData.One a b) :
    toStrictThreeData.compOne (toStrictThreeData.idOne a) f = f
  /-- Identity 1-cells are strict right units for 0-composition. -/
  oneIdRight {a b : toStrictThreeData.Obj} (f : toStrictThreeData.One a b) :
    toStrictThreeData.compOne f (toStrictThreeData.idOne b) = f
  /-- 1-composition of 2-cells is strictly associative. -/
  twoOneAssoc {a b : toStrictThreeData.Obj}
    {f g h k : toStrictThreeData.One a b}
    (α : toStrictThreeData.Two f g) (β : toStrictThreeData.Two g h)
    (γ : toStrictThreeData.Two h k) :
    toStrictThreeData.compTwoOne (toStrictThreeData.compTwoOne α β) γ
      = toStrictThreeData.compTwoOne α (toStrictThreeData.compTwoOne β γ)
  /-- Identity 2-cells are strict left units for 1-composition. -/
  twoOneIdLeft {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} (α : toStrictThreeData.Two f g) :
    toStrictThreeData.compTwoOne (toStrictThreeData.idTwo f) α = α
  /-- Identity 2-cells are strict right units for 1-composition. -/
  twoOneIdRight {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} (α : toStrictThreeData.Two f g) :
    toStrictThreeData.compTwoOne α (toStrictThreeData.idTwo g) = α
  /-- 0-composition of 2-cells is strictly associative, up to transport along
  1-cell associativity. -/
  twoZeroAssoc {a b c d : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} {h k : toStrictThreeData.One b c}
    {l m : toStrictThreeData.One c d}
    (α : toStrictThreeData.Two f g) (β : toStrictThreeData.Two h k)
    (γ : toStrictThreeData.Two l m) :
    castTwo toStrictThreeData (oneAssoc f h l)
        (oneAssoc g k m)
        (toStrictThreeData.compTwoZero
          (toStrictThreeData.compTwoZero α β) γ)
      = toStrictThreeData.compTwoZero α
          (toStrictThreeData.compTwoZero β γ)
  /-- 0-composition of identity 2-cells is the identity 2-cell. -/
  twoZeroId {a b c : toStrictThreeData.Obj}
    {f : toStrictThreeData.One a b} {h : toStrictThreeData.One b c} :
    toStrictThreeData.compTwoZero (toStrictThreeData.idTwo f)
        (toStrictThreeData.idTwo h)
      = toStrictThreeData.idTwo (toStrictThreeData.compOne f h)
  /-- Whiskering a 2-cell on the left by the identity 2-cell on an identity
  1-cell recovers the 2-cell, up to transport along 1-cell units. -/
  twoZeroIdLeft {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} (α : toStrictThreeData.Two f g) :
    castTwo toStrictThreeData (oneIdLeft f)
        (oneIdLeft g)
        (toStrictThreeData.compTwoZero
          (toStrictThreeData.idTwo (toStrictThreeData.idOne a)) α) = α
  /-- Whiskering a 2-cell on the right by the identity 2-cell on an identity
  1-cell recovers the 2-cell, up to transport along 1-cell units. -/
  twoZeroIdRight {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} (α : toStrictThreeData.Two f g) :
    castTwo toStrictThreeData (oneIdRight f)
        (oneIdRight g)
        (toStrictThreeData.compTwoZero α
          (toStrictThreeData.idTwo (toStrictThreeData.idOne b))) = α
  /-- Middle-four interchange between 0- and 1-composition of 2-cells. -/
  interchangeTwo {a b c : toStrictThreeData.Obj}
    {f g g' : toStrictThreeData.One a b}
    {h k k' : toStrictThreeData.One b c}
    (α : toStrictThreeData.Two f g) (β : toStrictThreeData.Two h k)
    (γ : toStrictThreeData.Two g g') (δ : toStrictThreeData.Two k k') :
    toStrictThreeData.compTwoOne (toStrictThreeData.compTwoZero α β)
        (toStrictThreeData.compTwoZero γ δ)
      = toStrictThreeData.compTwoZero (toStrictThreeData.compTwoOne α γ)
          (toStrictThreeData.compTwoOne β δ)
  /-- 2-composition of 3-cells is strictly associative. -/
  threeTwoAssoc {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b}
    {α β γ δ : toStrictThreeData.Two f g}
    (Γ : toStrictThreeData.Three α β) (Δ : toStrictThreeData.Three β γ)
    (Ε : toStrictThreeData.Three γ δ) :
    toStrictThreeData.compThreeTwo (toStrictThreeData.compThreeTwo Γ Δ) Ε
      = toStrictThreeData.compThreeTwo Γ
          (toStrictThreeData.compThreeTwo Δ Ε)
  /-- Identity 3-cells are strict left units for 2-composition. -/
  threeTwoIdLeft {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} {α β : toStrictThreeData.Two f g}
    (Γ : toStrictThreeData.Three α β) :
    toStrictThreeData.compThreeTwo (toStrictThreeData.idThree α) Γ = Γ
  /-- Identity 3-cells are strict right units for 2-composition. -/
  threeTwoIdRight {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} {α β : toStrictThreeData.Two f g}
    (Γ : toStrictThreeData.Three α β) :
    toStrictThreeData.compThreeTwo Γ (toStrictThreeData.idThree β) = Γ
  /-- 1-composition of 3-cells is strictly associative, up to transport along
  1-composition associativity of 2-cells. -/
  threeOneAssoc {a b : toStrictThreeData.Obj}
    {f g h k : toStrictThreeData.One a b}
    {α β : toStrictThreeData.Two f g} {γ δ : toStrictThreeData.Two g h}
    {ε ζ : toStrictThreeData.Two h k}
    (Γ : toStrictThreeData.Three α β) (Δ : toStrictThreeData.Three γ δ)
    (Ε : toStrictThreeData.Three ε ζ) :
    castThree toStrictThreeData (twoOneAssoc α γ ε)
        (twoOneAssoc β δ ζ)
        (toStrictThreeData.compThreeOne
          (toStrictThreeData.compThreeOne Γ Δ) Ε)
      = toStrictThreeData.compThreeOne Γ
          (toStrictThreeData.compThreeOne Δ Ε)
  /-- The identity 3-cell on an identity 2-cell is a strict left unit for
  1-composition, up to transport along 2-cell units. -/
  threeOneIdLeft {a b : toStrictThreeData.Obj}
    {g h : toStrictThreeData.One a b} {γ δ : toStrictThreeData.Two g h}
    (Δ : toStrictThreeData.Three γ δ) :
    castThree toStrictThreeData (twoOneIdLeft γ)
        (twoOneIdLeft δ)
        (toStrictThreeData.compThreeOne
          (toStrictThreeData.idThree (toStrictThreeData.idTwo g)) Δ) = Δ
  /-- The identity 3-cell on an identity 2-cell is a strict right unit for
  1-composition, up to transport along 2-cell units. -/
  threeOneIdRight {a b : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} {α β : toStrictThreeData.Two f g}
    (Γ : toStrictThreeData.Three α β) :
    castThree toStrictThreeData (twoOneIdRight α)
        (twoOneIdRight β)
        (toStrictThreeData.compThreeOne Γ
          (toStrictThreeData.idThree (toStrictThreeData.idTwo g))) = Γ
  /-- 1-composition of identity 3-cells is the identity 3-cell. -/
  threeOneId {a b : toStrictThreeData.Obj}
    {f g h : toStrictThreeData.One a b}
    (α : toStrictThreeData.Two f g) (β : toStrictThreeData.Two g h) :
    toStrictThreeData.compThreeOne (toStrictThreeData.idThree α)
        (toStrictThreeData.idThree β)
      = toStrictThreeData.idThree (toStrictThreeData.compTwoOne α β)
  /-- 0-composition of 3-cells is strictly associative, up to a two-layer
  transport along 1-cell associativity followed by a one-layer transport
  along 2-cell 0-associativity. -/
  threeZeroAssoc {a b c d : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} {h k : toStrictThreeData.One b c}
    {l m : toStrictThreeData.One c d}
    {α β : toStrictThreeData.Two f g} {γ δ : toStrictThreeData.Two h k}
    {ε ζ : toStrictThreeData.Two l m}
    (Γ : toStrictThreeData.Three α β) (Δ : toStrictThreeData.Three γ δ)
    (Ε : toStrictThreeData.Three ε ζ) :
    castThree toStrictThreeData (twoZeroAssoc α γ ε)
        (twoZeroAssoc β δ ζ)
        (castThreeOver toStrictThreeData (oneAssoc f h l)
          (oneAssoc g k m)
          (toStrictThreeData.compThreeZero
            (toStrictThreeData.compThreeZero Γ Δ) Ε))
      = toStrictThreeData.compThreeZero Γ
          (toStrictThreeData.compThreeZero Δ Ε)
  /-- The identity 3-cell on the double identity is a strict left unit for
  0-composition, up to transports along the unit laws below. -/
  threeZeroIdLeft {a c : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a c} {α β : toStrictThreeData.Two f g}
    (Γ : toStrictThreeData.Three α β) :
    castThree toStrictThreeData (twoZeroIdLeft α)
        (twoZeroIdLeft β)
        (castThreeOver toStrictThreeData (oneIdLeft f)
          (oneIdLeft g)
          (toStrictThreeData.compThreeZero
            (toStrictThreeData.idThree
              (toStrictThreeData.idTwo (toStrictThreeData.idOne a))) Γ)) = Γ
  /-- The identity 3-cell on the double identity is a strict right unit for
  0-composition, up to transports along the unit laws below. -/
  threeZeroIdRight {a c : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a c} {α β : toStrictThreeData.Two f g}
    (Γ : toStrictThreeData.Three α β) :
    castThree toStrictThreeData (twoZeroIdRight α)
        (twoZeroIdRight β)
        (castThreeOver toStrictThreeData (oneIdRight f)
          (oneIdRight g)
          (toStrictThreeData.compThreeZero Γ
            (toStrictThreeData.idThree
              (toStrictThreeData.idTwo (toStrictThreeData.idOne c))))) = Γ
  /-- 0-composition of identity 3-cells is the identity 3-cell. -/
  threeZeroId {a b c : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} {h k : toStrictThreeData.One b c}
    (α : toStrictThreeData.Two f g) (γ : toStrictThreeData.Two h k) :
    toStrictThreeData.compThreeZero (toStrictThreeData.idThree α)
        (toStrictThreeData.idThree γ)
      = toStrictThreeData.idThree (toStrictThreeData.compTwoZero α γ)
  /-- Middle-four interchange between 1- and 2-composition of 3-cells. -/
  interchangeThreeOneTwo {a b : toStrictThreeData.Obj}
    {f g h : toStrictThreeData.One a b}
    {α β γ : toStrictThreeData.Two f g}
    {α' β' γ' : toStrictThreeData.Two g h}
    (Γ : toStrictThreeData.Three α β) (Δ : toStrictThreeData.Three β γ)
    (Γ' : toStrictThreeData.Three α' β')
    (Δ' : toStrictThreeData.Three β' γ') :
    toStrictThreeData.compThreeTwo
        (toStrictThreeData.compThreeOne Γ Γ')
        (toStrictThreeData.compThreeOne Δ Δ')
      = toStrictThreeData.compThreeOne
          (toStrictThreeData.compThreeTwo Γ Δ)
          (toStrictThreeData.compThreeTwo Γ' Δ')
  /-- Middle-four interchange between 0- and 2-composition of 3-cells. -/
  interchangeThreeZeroTwo {a b c : toStrictThreeData.Obj}
    {f g : toStrictThreeData.One a b} {h k : toStrictThreeData.One b c}
    {α β γ : toStrictThreeData.Two f g}
    {δ ε ζ : toStrictThreeData.Two h k}
    (Γ : toStrictThreeData.Three α β) (Δ : toStrictThreeData.Three β γ)
    (Ε : toStrictThreeData.Three δ ε) (Ζ : toStrictThreeData.Three ε ζ) :
    toStrictThreeData.compThreeTwo
        (toStrictThreeData.compThreeZero Γ Ε)
        (toStrictThreeData.compThreeZero Δ Ζ)
      = toStrictThreeData.compThreeZero
          (toStrictThreeData.compThreeTwo Γ Δ)
          (toStrictThreeData.compThreeTwo Ε Ζ)
  /-- Middle-four interchange between 0- and 1-composition of 3-cells, up to
  transport along 2-cell interchange. -/
  interchangeThreeZeroOne {a b c : toStrictThreeData.Obj}
    {f g g' : toStrictThreeData.One a b}
    {h k k' : toStrictThreeData.One b c}
    {α₁ β₁ : toStrictThreeData.Two f g}
    {γ₁ δ₁ : toStrictThreeData.Two g g'}
    {α₂ β₂ : toStrictThreeData.Two h k}
    {γ₂ δ₂ : toStrictThreeData.Two k k'}
    (Γ₁ : toStrictThreeData.Three α₁ β₁)
    (Δ₁ : toStrictThreeData.Three γ₁ δ₁)
    (Γ₂ : toStrictThreeData.Three α₂ β₂)
    (Δ₂ : toStrictThreeData.Three γ₂ δ₂) :
    castThree toStrictThreeData
        (interchangeTwo α₁ α₂ γ₁ γ₂)
        (interchangeTwo β₁ β₂ δ₁ δ₂)
        (toStrictThreeData.compThreeOne
          (toStrictThreeData.compThreeZero Γ₁ Γ₂)
          (toStrictThreeData.compThreeZero Δ₁ Δ₂))
      = toStrictThreeData.compThreeZero
          (toStrictThreeData.compThreeOne Γ₁ Δ₁)
          (toStrictThreeData.compThreeOne Γ₂ Δ₂)

-- Terminating simp normal forms for the strict unit and identity laws above,
-- via post-declaration attributes on the projections (the pinned-Mathlib
-- `Functor.map_id` pattern). Associativity and interchange stay explicit.
attribute [simp] StrictThreeCategory.oneIdLeft StrictThreeCategory.oneIdRight
  StrictThreeCategory.twoOneIdLeft StrictThreeCategory.twoOneIdRight
  StrictThreeCategory.twoZeroId StrictThreeCategory.twoZeroIdLeft
  StrictThreeCategory.twoZeroIdRight StrictThreeCategory.threeTwoIdLeft
  StrictThreeCategory.threeTwoIdRight StrictThreeCategory.threeOneIdLeft
  StrictThreeCategory.threeOneIdRight StrictThreeCategory.threeOneId
  StrictThreeCategory.threeZeroIdLeft StrictThreeCategory.threeZeroIdRight
  StrictThreeCategory.threeZeroId

/-- A strict 3-functor between strict 3-categories: maps on cells at every
dimension preserving identities and all compositions. Preservation of
transverse (0- and 1-) compositions of 2- and 3-cells holds up to transport
along the preservation proofs one dimension down, using the target's
transport helpers. -/
structure StrictThreeFunctor
    (C : StrictThreeCategory.{u₁, v₁, w₁, x₁})
    (D : StrictThreeCategory.{u₂, v₂, w₂, x₂}) where
  /-- Action on objects. -/
  mapObj : C.Obj → D.Obj
  /-- Action on 1-cells. -/
  mapOne {a b : C.Obj} : C.One a b → D.One (mapObj a) (mapObj b)
  /-- Action on 2-cells. -/
  mapTwo {a b : C.Obj} {f g : C.One a b} :
    C.Two f g → D.Two (mapOne f) (mapOne g)
  /-- Action on 3-cells. -/
  mapThree {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g} :
    C.Three α β → D.Three (mapTwo α) (mapTwo β)
  /-- Preservation of identity 1-cells. -/
  mapIdOne (a : C.Obj) : mapOne (C.idOne a) = D.idOne (mapObj a)
  /-- Preservation of 0-composition of 1-cells. -/
  mapCompOne {a b c : C.Obj} (f : C.One a b) (g : C.One b c) :
    mapOne (C.compOne f g) = D.compOne (mapOne f) (mapOne g)
  /-- Preservation of identity 2-cells. -/
  mapIdTwo {a b : C.Obj} (f : C.One a b) :
    mapTwo (C.idTwo f) = D.idTwo (mapOne f)
  /-- Preservation of vertical composition of 2-cells. -/
  mapCompTwoOne {a b : C.Obj} {f g h : C.One a b}
    (α : C.Two f g) (β : C.Two g h) :
    mapTwo (C.compTwoOne α β) = D.compTwoOne (mapTwo α) (mapTwo β)
  /-- Preservation of horizontal composition of 2-cells, up to transport
  along `mapCompOne` in the target. -/
  mapCompTwoZero {a b c : C.Obj} {f g : C.One a b} {h k : C.One b c}
    (α : C.Two f g) (β : C.Two h k) :
    mapTwo (C.compTwoZero α β)
      = D.castTwo (mapCompOne f h).symm (mapCompOne g k).symm
          (D.compTwoZero (mapTwo α) (mapTwo β))
  /-- Preservation of identity 3-cells. -/
  mapIdThree {a b : C.Obj} {f g : C.One a b} {α : C.Two f g} :
    mapThree (C.idThree α) = D.idThree (mapTwo α)
  /-- Preservation of 2-composition of 3-cells. -/
  mapCompThreeTwo {a b : C.Obj} {f g : C.One a b}
    {α β γ : C.Two f g}
    (Γ : C.Three α β) (Δ : C.Three β γ) :
    mapThree (C.compThreeTwo Γ Δ)
      = D.compThreeTwo (mapThree Γ) (mapThree Δ)
  /-- Preservation of 1-composition of 3-cells, up to transport along
  `mapCompTwoOne` in the target. -/
  mapCompThreeOne {a b : C.Obj} {f g h : C.One a b}
    {α β : C.Two f g} {γ δ : C.Two g h}
    (Γ : C.Three α β) (Δ : C.Three γ δ) :
    mapThree (C.compThreeOne Γ Δ)
      = D.castThree (mapCompTwoOne α γ).symm (mapCompTwoOne β δ).symm
          (D.compThreeOne (mapThree Γ) (mapThree Δ))
  /-- Preservation of 0-composition of 3-cells, up to two-layer transport
  along `mapCompOne` followed by one-layer transport along
  `mapCompTwoZero` in the target. -/
  mapCompThreeZero {a b c : C.Obj} {f g : C.One a b} {h k : C.One b c}
    {α β : C.Two f g} {γ δ : C.Two h k}
    (Γ : C.Three α β) (Δ : C.Three γ δ) :
    mapThree (C.compThreeZero Γ Δ)
      = D.castThree (mapCompTwoZero α γ).symm (mapCompTwoZero β δ).symm
          (D.castThreeOver (mapCompOne f h).symm (mapCompOne g k).symm
            (D.compThreeZero (mapThree Γ) (mapThree Δ)))

-- Terminating simp normal forms for homogeneous functor preservation, via
-- post-declaration attributes on the projections. Heterogeneous preservation
-- (`mapCompTwoZero`, `mapCompThreeOne`, `mapCompThreeZero`) stays explicit.
attribute [simp] StrictThreeFunctor.mapIdOne StrictThreeFunctor.mapCompOne
  StrictThreeFunctor.mapIdTwo StrictThreeFunctor.mapCompTwoOne
  StrictThreeFunctor.mapIdThree StrictThreeFunctor.mapCompThreeTwo

namespace StrictThreeFunctor

/-- A strict 3-functor commutes with 2-cell transport. -/
@[simp]
theorem mapCastTwo {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    (G : StrictThreeFunctor C D) {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    (X : C.Two f g) :
    G.mapTwo (C.castTwo hf hg X)
      = D.castTwo (congrArg G.mapOne hf) (congrArg G.mapOne hg)
          (G.mapTwo X) := by
  subst hf
  subst hg
  rfl

/-- A strict 3-functor commutes with 3-cell transport. -/
@[simp]
theorem mapCastThree {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    (G : StrictThreeFunctor C D) {a b : C.Obj}
    {f g : C.One a b} {α α' β β' : C.Two f g}
    (hα : α = α') (hβ : β = β') (Γ : C.Three α β) :
    G.mapThree (C.castThree hα hβ Γ)
      = D.castThree (congrArg G.mapTwo hα) (congrArg G.mapTwo hβ)
          (G.mapThree Γ) := by
  subst hα
  subst hβ
  rfl

/-- A strict 3-functor commutes with two-layer 3-cell transport. -/
@[simp]
theorem mapCastThreeOver {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    (G : StrictThreeFunctor C D) {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α β : C.Two f g} (Γ : C.Three α β) :
    G.mapThree (C.castThreeOver hf hg Γ)
      = D.castThree (G.mapCastTwo hf hg α).symm (G.mapCastTwo hf hg β).symm
          (D.castThreeOver (congrArg G.mapOne hf) (congrArg G.mapOne hg)
            (G.mapThree Γ)) := by
  subst hf
  subst hg
  rfl

/-- Identity strict 3-functor. -/
def id (C : StrictThreeCategory.{u₁, v₁, w₁, x₁}) :
    StrictThreeFunctor C C where
  mapObj a := a
  mapOne f := f
  mapTwo α := α
  mapThree Γ := Γ
  mapIdOne _ := rfl
  mapCompOne _ _ := rfl
  mapIdTwo _ := rfl
  mapCompTwoOne _ _ := rfl
  mapCompTwoZero _ _ := (C.castTwo_rfl _).symm
  mapIdThree := rfl
  mapCompThreeTwo _ _ := rfl
  mapCompThreeOne _ _ := (C.castThree_rfl _).symm
  mapCompThreeZero _ _ := (C.castThree_castThreeOver_rfl _).symm

/-- Composition of strict 3-functors, diagrammatic order: first `F`,
then `G`. -/
def comp {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    {E : StrictThreeCategory.{u₃, v₃, w₃, x₃}}
    (F : StrictThreeFunctor C D) (G : StrictThreeFunctor D E) :
    StrictThreeFunctor C E where
  mapObj a := G.mapObj (F.mapObj a)
  mapOne f := G.mapOne (F.mapOne f)
  mapTwo α := G.mapTwo (F.mapTwo α)
  mapThree Γ := G.mapThree (F.mapThree Γ)
  mapIdOne a := by
    show G.mapOne (F.mapOne (C.idOne a)) = E.idOne (G.mapObj (F.mapObj a))
    rw [F.mapIdOne, G.mapIdOne]
  mapCompOne f g := by
    show G.mapOne (F.mapOne (C.compOne f g))
      = E.compOne (G.mapOne (F.mapOne f)) (G.mapOne (F.mapOne g))
    rw [F.mapCompOne, G.mapCompOne]
  mapIdTwo f := by
    show G.mapTwo (F.mapTwo (C.idTwo f)) = E.idTwo (G.mapOne (F.mapOne f))
    rw [F.mapIdTwo, G.mapIdTwo]
  mapCompTwoOne α β := by
    show G.mapTwo (F.mapTwo (C.compTwoOne α β))
      = E.compTwoOne (G.mapTwo (F.mapTwo α)) (G.mapTwo (F.mapTwo β))
    rw [F.mapCompTwoOne, G.mapCompTwoOne]
  mapCompTwoZero α β := by
    show G.mapTwo (F.mapTwo (C.compTwoZero α β)) = E.castTwo _ _ _
    rw [F.mapCompTwoZero, mapCastTwo, G.mapCompTwoZero, E.castTwo_castTwo]
  mapIdThree := by
    intro a b f g α
    show G.mapThree (F.mapThree (C.idThree α)) = E.idThree _
    rw [F.mapIdThree, G.mapIdThree]
  mapCompThreeTwo Γ Δ := by
    show G.mapThree (F.mapThree (C.compThreeTwo Γ Δ)) = E.compThreeTwo _ _
    rw [F.mapCompThreeTwo, G.mapCompThreeTwo]
  mapCompThreeOne Γ Δ := by
    show G.mapThree (F.mapThree (C.compThreeOne Γ Δ))
      = E.castThree _ _ (E.compThreeOne _ _)
    rw [F.mapCompThreeOne, mapCastThree, G.mapCompThreeOne,
      E.castThree_castThree]
  mapCompThreeZero Γ Δ := by
    show G.mapThree (F.mapThree (C.compThreeZero Γ Δ))
      = E.castThree _ _ (E.castThreeOver _ _ (E.compThreeZero _ _))
    rw [F.mapCompThreeZero, mapCastThree, mapCastThreeOver,
      G.mapCompThreeZero, E.castThreeOver_castThree,
      E.castThreeOver_castThreeOver, E.castThree_castThree,
      E.castThree_castThree, E.castThree_castThree]

/-- Object map of the identity strict 3-functor. -/
@[simp]
theorem id_mapObj {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}} (a : C.Obj) :
    (id C).mapObj a = a := rfl

/-- 1-cell map of the identity strict 3-functor. -/
@[simp]
theorem id_mapOne {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {a b : C.Obj} (f : C.One a b) : (id C).mapOne f = f := rfl

/-- 2-cell map of the identity strict 3-functor. -/
@[simp]
theorem id_mapTwo {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    (id C).mapTwo α = α := rfl

/-- 3-cell map of the identity strict 3-functor. -/
@[simp]
theorem id_mapThree {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) : (id C).mapThree Γ = Γ := rfl

/-- Object map of a composite strict 3-functor. -/
@[simp]
theorem comp_mapObj {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    {E : StrictThreeCategory.{u₃, v₃, w₃, x₃}}
    (F : StrictThreeFunctor C D) (G : StrictThreeFunctor D E)
    (a : C.Obj) : (comp F G).mapObj a = G.mapObj (F.mapObj a) := rfl

/-- 1-cell map of a composite strict 3-functor. -/
@[simp]
theorem comp_mapOne {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    {E : StrictThreeCategory.{u₃, v₃, w₃, x₃}}
    (F : StrictThreeFunctor C D) (G : StrictThreeFunctor D E)
    {a b : C.Obj} (f : C.One a b) :
    (comp F G).mapOne f = G.mapOne (F.mapOne f) := rfl

/-- 2-cell map of a composite strict 3-functor. -/
@[simp]
theorem comp_mapTwo {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    {E : StrictThreeCategory.{u₃, v₃, w₃, x₃}}
    (F : StrictThreeFunctor C D) (G : StrictThreeFunctor D E)
    {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    (comp F G).mapTwo α = G.mapTwo (F.mapTwo α) := rfl

/-- 3-cell map of a composite strict 3-functor. -/
@[simp]
theorem comp_mapThree {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    {E : StrictThreeCategory.{u₃, v₃, w₃, x₃}}
    (F : StrictThreeFunctor C D) (G : StrictThreeFunctor D E)
    {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    (comp F G).mapThree Γ = G.mapThree (F.mapThree Γ) := rfl

/-- Transport-aware extensionality for strict 3-functors.

Public signature:
`StrictThreeFunctor.ext (hObj) (hOne) (hTwo) (hThree) : F = G` where
`hObj : ∀ a, F.mapObj a = G.mapObj a` and the cell hypotheses are heterogeneous:
`hOne : ∀ {a b} (f : C.One a b), HEq (F.mapOne f) (G.mapOne f)`,
`hTwo : ∀ {a b} {f g} (α : C.Two f g), HEq (F.mapTwo α) (G.mapTwo α)`,
`hThree : ∀ {a b} {f g} {α β} (Γ : C.Three α β), HEq (F.mapThree Γ) (G.mapThree Γ)`.

Dependent boundaries are handled soundly by `HEq`: the 1-cell maps live in
types depending on `mapObj`, the 2-cell maps in types depending on `mapOne`,
and the 3-cell maps in types depending on `mapTwo`, so plain `Eq` cannot even
be stated before the earlier maps agree. Consumers supply `HEq.rfl` when both
sides are definitionally equal and `subst`/`cases` otherwise; no explicit
target-side transports are needed at the call site.

Intended consumers: the ordinary-category laws for `StrictThreeCategory`
(`id_comp`, `comp_id`, `assoc` are proved by `cases` plus `rfl`, and `ext`
discharges the same goals from pointwise data), uniqueness of the functor
induced by the single-2-cell attachment (agreement on the old category plus
the fresh cell gives all four hypotheses), and pushout commuting triangles
(two composites agreeing pointwise on objects and cells are equal). -/
@[ext]
theorem ext {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
    {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
    {F G : StrictThreeFunctor C D}
    (hObj : ∀ a, F.mapObj a = G.mapObj a)
    (hOne : ∀ {a b : C.Obj} (f : C.One a b), HEq (F.mapOne f) (G.mapOne f))
    (hTwo : ∀ {a b : C.Obj} {f g : C.One a b} (α : C.Two f g),
      HEq (F.mapTwo α) (G.mapTwo α))
    (hThree : ∀ {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g}
      (Γ : C.Three α β), HEq (F.mapThree Γ) (G.mapThree Γ)) :
    F = G := by
  obtain ⟨oF, oneF, twoF, threeF, idOneF, compOneF, idTwoF, compTwoOneF,
    compTwoZeroF, idThreeF, compThreeTwoF, compThreeOneF,
    compThreeZeroF⟩ := F
  obtain ⟨oG, oneG, twoG, threeG, idOneG, compOneG, idTwoG, compTwoOneG,
    compTwoZeroG, idThreeG, compThreeTwoG, compThreeOneG,
    compThreeZeroG⟩ := G
  dsimp only at hObj hOne hTwo hThree
  have hObjEq : oF = oG := funext hObj
  subst hObjEq
  have hOnePoint : ∀ (a b : C.Obj) (f : C.One a b), oneF f = oneG f :=
    fun a b f => eq_of_heq (hOne f)
  have hOneEq :=
    funext (fun a => funext (fun b => funext (fun f => hOnePoint a b f)))
  subst hOneEq
  have hTwoPoint : ∀ (a b : C.Obj) (f g : C.One a b) (α : C.Two f g),
      twoF α = twoG α :=
    fun a b f g α => eq_of_heq (hTwo α)
  have hTwoEq :=
    funext (fun a =>
      funext (fun b =>
        funext (fun f => funext (fun g => funext (fun α => hTwoPoint a b f g α)))))
  subst hTwoEq
  have hThreePoint : ∀ (a b : C.Obj) (f g : C.One a b) (α β : C.Two f g)
      (Γ : C.Three α β), threeF Γ = threeG Γ :=
    fun a b f g α β Γ => eq_of_heq (hThree Γ)
  have hThreeEq :=
    funext (fun a =>
      funext (fun b =>
        funext (fun f =>
          funext (fun g =>
            funext (fun α => funext (fun β => funext (fun Γ => hThreePoint a b f g α β Γ)))))))
  subst hThreeEq
  rfl

-- Conservative simp surface: the homogeneous functor-map projections above
-- (`mapIdOne`, `mapCompOne`, `mapIdTwo`, `mapCompTwoOne`, `mapIdThree`,
-- `mapCompThreeTwo`), the unit/identity projections of `StrictThreeCategory`,
-- cast normal forms, and `id`/`comp` action lemmas are `simp` and terminating.
-- Associativity (`oneAssoc`, `twoOneAssoc`, `twoZeroAssoc`, `threeTwoAssoc`,
-- `threeOneAssoc`, `threeZeroAssoc`), all interchange lemmas
-- (`interchangeTwo`, `interchangeThreeOneTwo`, `interchangeThreeZeroTwo`,
-- `interchangeThreeZeroOne`), and heterogeneous functor preservation
-- (`mapCompTwoZero`, `mapCompThreeOne`, `mapCompThreeZero`) stay explicit:
-- rewrite them with `rw` to avoid simp loops.

end StrictThreeFunctor

/-- The ordinary category of strict 3-categories and strict 3-functors. -/
instance : Category (StrictThreeCategory.{u, v, w, x}) where
  Hom := StrictThreeFunctor
  id := StrictThreeFunctor.id
  comp := StrictThreeFunctor.comp
  id_comp F := by cases F; rfl
  comp_id F := by cases F; rfl
  assoc F G H := by cases F; cases G; cases H; rfl

namespace StrictThreeCategory

/-- The discrete strict 3-category on a type: 1-cells are equalities, and
parallel 2- and 3-cells are unique (any two parallel 1-cells are equal by
proof irrelevance), with composition by transitivity. -/
def discrete (T : Type u) : StrictThreeCategory.{u, 0, 0, 0} where
  Obj := T
  One a b := PLift (a = b)
  Two _ _ := PUnit
  Three _ _ := PUnit
  idOne a := PLift.up rfl
  compOne f g := PLift.up (f.down.trans g.down)
  idTwo _ := PUnit.unit
  compTwoZero _ _ := PUnit.unit
  compTwoOne _ _ := PUnit.unit
  idThree _ := PUnit.unit
  compThreeZero _ _ := PUnit.unit
  compThreeOne _ _ := PUnit.unit
  compThreeTwo _ _ := PUnit.unit
  oneAssoc := fun f g h => by
    cases f with
    | up h₁ =>
      cases g with
      | up h₂ =>
        cases h with
        | up h₃ =>
          cases h₁
          cases h₂
          cases h₃
          rfl
  oneIdLeft := fun f => by
    cases f with
    | up h =>
      cases h
      rfl
  oneIdRight := fun f => by
    cases f with
    | up h =>
      cases h
      rfl
  twoOneAssoc := by intros; exact Subsingleton.elim _ _
  twoOneIdLeft := by intros; exact Subsingleton.elim _ _
  twoOneIdRight := by intros; exact Subsingleton.elim _ _
  twoZeroAssoc := by intros; exact Subsingleton.elim _ _
  twoZeroId := by intros; exact Subsingleton.elim _ _
  twoZeroIdLeft := by intros; exact Subsingleton.elim _ _
  twoZeroIdRight := by intros; exact Subsingleton.elim _ _
  interchangeTwo := by intros; exact Subsingleton.elim _ _
  threeTwoAssoc := by intros; exact Subsingleton.elim _ _
  threeTwoIdLeft := by intros; exact Subsingleton.elim _ _
  threeTwoIdRight := by intros; exact Subsingleton.elim _ _
  threeOneAssoc := by intros; exact Subsingleton.elim _ _
  threeOneIdLeft := by intros; exact Subsingleton.elim _ _
  threeOneIdRight := by intros; exact Subsingleton.elim _ _
  threeOneId := by intros; exact Subsingleton.elim _ _
  threeZeroAssoc := by intros; exact Subsingleton.elim _ _
  threeZeroIdLeft := by intros; exact Subsingleton.elim _ _
  threeZeroIdRight := by intros; exact Subsingleton.elim _ _
  threeZeroId := by intros; exact Subsingleton.elim _ _
  interchangeThreeOneTwo := by intros; exact Subsingleton.elim _ _
  interchangeThreeZeroTwo := by intros; exact Subsingleton.elim _ _
  interchangeThreeZeroOne := by intros; exact Subsingleton.elim _ _

/-- The codiscrete (indiscrete) strict 3-category on a type: exactly one
cell of each shape at every level, with the unique possible operations.
Every law holds by uniqueness of the inhabitant. -/
def codiscrete (T : Type u) : StrictThreeCategory.{u, 0, 0, 0} where
  Obj := T
  One _ _ := PUnit
  Two _ _ := PUnit
  Three _ _ := PUnit
  idOne _ := PUnit.unit
  compOne _ _ := PUnit.unit
  idTwo _ := PUnit.unit
  compTwoZero _ _ := PUnit.unit
  compTwoOne _ _ := PUnit.unit
  idThree _ := PUnit.unit
  compThreeZero _ _ := PUnit.unit
  compThreeOne _ _ := PUnit.unit
  compThreeTwo _ _ := PUnit.unit
  oneAssoc := by intros; exact Subsingleton.elim _ _
  oneIdLeft := by intros; exact Subsingleton.elim _ _
  oneIdRight := by intros; exact Subsingleton.elim _ _
  twoOneAssoc := by intros; exact Subsingleton.elim _ _
  twoOneIdLeft := by intros; exact Subsingleton.elim _ _
  twoOneIdRight := by intros; exact Subsingleton.elim _ _
  twoZeroAssoc := by intros; exact Subsingleton.elim _ _
  twoZeroId := by intros; exact Subsingleton.elim _ _
  twoZeroIdLeft := by intros; exact Subsingleton.elim _ _
  twoZeroIdRight := by intros; exact Subsingleton.elim _ _
  interchangeTwo := by intros; exact Subsingleton.elim _ _
  threeTwoAssoc := by intros; exact Subsingleton.elim _ _
  threeTwoIdLeft := by intros; exact Subsingleton.elim _ _
  threeTwoIdRight := by intros; exact Subsingleton.elim _ _
  threeOneAssoc := by intros; exact Subsingleton.elim _ _
  threeOneIdLeft := by intros; exact Subsingleton.elim _ _
  threeOneIdRight := by intros; exact Subsingleton.elim _ _
  threeOneId := by intros; exact Subsingleton.elim _ _
  threeZeroAssoc := by intros; exact Subsingleton.elim _ _
  threeZeroIdLeft := by intros; exact Subsingleton.elim _ _
  threeZeroIdRight := by intros; exact Subsingleton.elim _ _
  threeZeroId := by intros; exact Subsingleton.elim _ _
  interchangeThreeOneTwo := by intros; exact Subsingleton.elim _ _
  interchangeThreeZeroTwo := by intros; exact Subsingleton.elim _ _
  interchangeThreeZeroOne := by intros; exact Subsingleton.elim _ _

end StrictThreeCategory

end CategoryTheory
