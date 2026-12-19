/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Recursive types and their trees

Amadio and Cardelli's equi-recursive types: types `α ::= t ∣ ⊥ ∣ ⊤ ∣ α → β ∣ μt. α`, where `t`
ranges over type variables and `μt` binds `t`. Types are identified up to renaming of bound
variables, which de Bruijn indices give for free (R. M. Amadio and L. Cardelli, "Subtyping
recursive types", *ACM Transactions on Programming Languages and Systems* 15(4):575–631, 1993,
Section 2.1).

Unlike the iso-recursive reading of `CSLibExt.Languages.LambdaCalculus.IsoRecursive`, in which
`fold` and `unfold` coerce between `μt. α` and its unfolding `[μt. α / t] α`, the equi-recursive
reading treats a recursive type and its unfolding as interchangeable, so no term-level coercion
is defined here.

A `Tree` is a finite-branching, possibly infinite tree over the ranked labels `{⊥⁰, ⊤⁰, →²}` and
the variable labels `{t⁰}` for each `t` a de Bruijn index (`loc.cit.`, Section 3.3): a partial map
from finite paths (sequences of natural numbers) to labels, whose domain is non-empty and
prefix-closed, and in which a node labeled with a symbol of rank `n` has exactly the children
`0, …, n - 1`.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.AmadioCardelli

/-- Recursive types with de Bruijn type variables: a type variable, the bottom and top types,
function types `a → b`, and the recursive type `μt. a`, binding `t` as variable `0` in `a`. -/
inductive Ty : Type
  /-- A de Bruijn type variable. -/
  | var (n : ℕ) : Ty
  /-- The bottom type. -/
  | bot : Ty
  /-- The top type. -/
  | top : Ty
  /-- Function types. -/
  | arr (a b : Ty) : Ty
  /-- The recursive type `μt. a`, binding `t` as variable `0` in `a`. -/
  | mu (a : Ty) : Ty
  deriving DecidableEq, Repr

/-- `a.shift d c` adds `d` to each free type variable of `a` with index at least `c`; indices are
counted from outside `a`, so variables bound inside `a` are unchanged. -/
def Ty.shift : Ty → ℕ → ℕ → Ty
  | .var n, d, c => if n < c then .var n else .var (n + d)
  | .bot, _, _ => .bot
  | .top, _, _ => .top
  | .arr a b, d, c => .arr (a.shift d c) (b.shift d c)
  | .mu a, d, c => .mu (a.shift d (c + 1))

/-- `a.substAt j s` replaces the free type variable `j` of `a` by `s` and lowers the free type
variables above `j` by one; `s` is read in the resulting context. Under each `mu` crossed, the
target index and the free variables of `s` are shifted up by one, so they are not captured. -/
def Ty.substAt : Ty → ℕ → Ty → Ty
  | .var n, j, s => if n < j then .var n else if n = j then s else .var (n - 1)
  | .bot, _, _ => .bot
  | .top, _, _ => .top
  | .arr a b, j, s => .arr (a.substAt j s) (b.substAt j s)
  | .mu a, j, s => .mu (a.substAt (j + 1) (s.shift 1 0))

/-- `a.subst s` substitutes `s` for type variable `0` of `a`, the variable bound by an enclosing
`mu`, and lowers the other free type variables. -/
def Ty.subst (a s : Ty) : Ty := a.substAt 0 s

/-- The unfolding `[μt. a / t] a` of the recursive type `μt. a` with body `a`. -/
def Ty.unfold (a : Ty) : Ty := a.subst (.mu a)

/-- Shifting the free type variables of `a` at or above `c` up by one and then substituting `s`
for variable `c` gives back `a`. -/
theorem Ty.substAt_shift (a : Ty) (c : ℕ) (s : Ty) : (a.shift 1 c).substAt c s = a := by
  induction a generalizing c s with
  | var n =>
      by_cases h : n < c
      · simp [Ty.shift, Ty.substAt, h]
      · have h₁ : ¬ n + 1 < c := by omega
        have h₂ : n + 1 ≠ c := by omega
        simp [Ty.shift, Ty.substAt, h, h₁, h₂]
  | bot => rfl
  | top => rfl
  | arr a b iha ihb => simp [Ty.shift, Ty.substAt, iha, ihb]
  | mu a ih => simp [Ty.shift, Ty.substAt, ih]

/-- The ranked labels of a recursive-type tree: a de Bruijn type variable and the bottom and top
labels, each of rank `0`, and the arrow label, of rank `2`. -/
inductive Label : Type
  /-- A de Bruijn type variable, of rank `0`. -/
  | var (n : ℕ) : Label
  /-- The bottom label, of rank `0`. -/
  | bot : Label
  /-- The top label, of rank `0`. -/
  | top : Label
  /-- The arrow label, of rank `2`. -/
  | arr : Label
  deriving DecidableEq, Repr

/-- The rank (number of children) of a label: `2` for `arr`, and `0` for every other label. -/
def Label.rank : Label → ℕ
  | .arr => 2
  | .var _ => 0
  | .bot => 0
  | .top => 0

/-- A tree over the ranked labels of `Label`: a partial map `label` from finite paths (sequences
of natural numbers) to labels, whose domain is non-empty (`nonempty`) and prefix-closed
(`prefix_closed`), and in which a node labeled with a symbol has exactly the children its rank
calls for (`children`). -/
structure Tree : Type where
  /-- The label at a path, when the path is in the tree's domain. -/
  label : List ℕ → Option Label
  /-- The tree's domain is non-empty: the root path `[]` carries a label. -/
  nonempty : (label []).isSome
  /-- The tree's domain is prefix-closed: a prefix of a path in the domain is in the domain. -/
  prefix_closed : ∀ p q, (label (p ++ q)).isSome → (label p).isSome
  /-- A node labeled `l` has exactly the children `0, …, l.rank - 1`. -/
  children : ∀ p l, label p = some l → ∀ i, (label (p ++ [i])).isSome ↔ i < l.rank

end Cslib.Languages.LambdaCalculus.AmadioCardelli
