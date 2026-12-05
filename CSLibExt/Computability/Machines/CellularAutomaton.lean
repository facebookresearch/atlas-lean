/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Cellular automata on `ℤ^d`

A `d`-dimensional cellular automaton is a triple `(S, N, f)` of a finite set `S` of states, a
neighbourhood vector `N` of `n` distinct elements of `ℤ^d`, and a local rule `f : S^n → S`.
Its global transition function `G` sends each configuration `c : ℤ^d → S` to the
configuration `e` with `e(x) = f(c(x + x₁), …, c(x + xₙ))` for every `x ∈ ℤ^d`. Injectivity,
surjectivity and bijectivity of the automaton are those of `G`, stated with Mathlib's
`Function.Injective`, `Function.Surjective` and `Function.Bijective`. The automaton is
reversible when some automaton with the same states and dimension inverts `G`, and nilpotent
when some positive iterate of `G` sends every configuration to one common configuration. The
shift `σᵢ` is the automaton with neighbourhood `(eᵢ)` and the identity local rule.

## References

* J. Kari, "Theory of cellular automata: a survey", _Theoretical Computer Science_
  334(1–3):3–33, 2005, Sections 2.1, 2.3 and 2.4.
-/

@[expose] public section

namespace Cslib.Computability

/-- A configuration: an assignment of a state to every cell of `ℤ^d`. -/
abbrev CellularAutomaton.Configuration (d : ℕ) (S : Type*) := (Fin d → ℤ) → S

open CellularAutomaton

/-- A `d`-dimensional cellular automaton: a finite set `S` of states (a type
with a `Finite` instance), a neighbourhood vector of `n` distinct offsets in
`ℤ^d`, and a local rule `f : S^n → S`. Algorithms receive `S`, `N` and `f`. -/
structure CellularAutomaton (d : ℕ) (S : Type*) [Finite S] where
  /-- The number `n` of neighbours. -/
  n : ℕ
  /-- The neighbourhood vector `N = (x₁, …, xₙ)`: `n` elements of `ℤ^d`. -/
  offsets : Fin n → (Fin d → ℤ)
  /-- The `n` neighbourhood offsets are distinct. -/
  offsets_injective : Function.Injective offsets
  /-- The local rule `f : S^n → S`. -/
  localRule : (Fin n → S) → S

namespace CellularAutomaton

variable {d : ℕ} {S : Type*} [Finite S]

/-- The global transition function `G`: `G(c)` is the configuration `e` with
`e(x) = f(c(x + x₁), …, c(x + xₙ))` for every `x ∈ ℤ^d`. The dynamics of the automaton is
that of `G`; two presentations can have the same global map, for instance when one adds a
neighbour that its local rule ignores. -/
def globalTrans (A : CellularAutomaton d S) (c : Configuration d S) : Configuration d S :=
  fun x => A.localRule (fun j => c (x + A.offsets j))

/-- The automaton is reversible when some cellular automaton with the same
states and dimension has global transition function `G'` with
`G ∘ G' = G' ∘ G = id`. -/
def IsReversible (A : CellularAutomaton d S) : Prop :=
  ∃ B : CellularAutomaton d S,
    A.globalTrans ∘ B.globalTrans = id ∧ B.globalTrans ∘ A.globalTrans = id

/-- The automaton is nilpotent when some positive iterate `G^n`, `n ≥ 1`, sends every
configuration to one common configuration. -/
def IsNilpotent (A : CellularAutomaton d S) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ e : Configuration d S, ∀ c, A.globalTrans^[n] c = e

variable (d S) in
/-- The shift `σᵢ`: the cellular automaton with neighbourhood `(eᵢ)` and the
identity as local rule, where `eᵢ` is the `i`-th unit vector. -/
def shift (i : Fin d) : CellularAutomaton d S where
  n := 1
  offsets := fun _ => (Pi.single i (1 : ℤ) : Fin d → ℤ)
  offsets_injective := fun a b _ => Subsingleton.elim a b
  localRule := fun v => v 0

end CellularAutomaton

end Cslib.Computability
