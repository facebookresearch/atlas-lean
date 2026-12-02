/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cellular automata on ℤ^d
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order

@[expose] public section

namespace Cslib.CellularAutomatonWanted

/-!
# Cellular automata on `ℤ^d`

A `d`-dimensional cellular automaton is a triple `(S, N, f)` of a finite set
`S` of states, a neighbourhood vector `N` of `n` distinct elements of `ℤ^d`,
and a local rule `f : S^n → S`. Its global transition function `G` sends each
configuration `c : ℤ^d → S` to the configuration `e` with
`e(x) = f(c(x + x₁), …, c(x + xₙ))` for every `x ∈ ℤ^d`. The automaton is
identified with `G`: it is injective, surjective or bijective when `G` is,
reversible when some automaton with the same states and dimension inverts `G`,
and nilpotent when some positive iterate of `G` is constant. The shift `σᵢ` is
the automaton with neighbourhood `(eᵢ)` and the identity local rule. The
configuration space carries the product of the discrete topologies; it is
compact, and global transition functions are continuous and commute with the
shifts.
-/

/-- A configuration: an assignment of a state to every cell of `ℤ^d`. -/
abbrev Configuration (d : ℕ) (S : Type*) := (Fin d → ℤ) → S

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

/-- The global transition function `G`: `G(c)` is the configuration `e` with
`e(x) = f(c(x + x₁), …, c(x + xₙ))` for every `x ∈ ℤ^d`. The automaton is
identified with `G`. -/
def CellularAutomaton.globalTrans {d : ℕ} {S : Type*} [Finite S]
    (A : CellularAutomaton d S) (c : Configuration d S) : Configuration d S :=
  fun x => A.localRule (fun j => c (x + A.offsets j))

/-- The automaton is injective when its global transition function is. -/
def CellularAutomaton.IsInjective {d : ℕ} {S : Type*} [Finite S]
    (A : CellularAutomaton d S) : Prop :=
  Function.Injective A.globalTrans

/-- The automaton is surjective when its global transition function is. -/
def CellularAutomaton.IsSurjective {d : ℕ} {S : Type*} [Finite S]
    (A : CellularAutomaton d S) : Prop :=
  Function.Surjective A.globalTrans

/-- The automaton is bijective when its global transition function is. -/
def CellularAutomaton.IsBijective {d : ℕ} {S : Type*} [Finite S]
    (A : CellularAutomaton d S) : Prop :=
  Function.Bijective A.globalTrans

/-- The automaton is reversible when some cellular automaton with the same
states and dimension has global transition function `G'` with
`G ∘ G' = G' ∘ G = id`. -/
def CellularAutomaton.IsReversible {d : ℕ} {S : Type*} [Finite S]
    (A : CellularAutomaton d S) : Prop :=
  ∃ B : CellularAutomaton d S,
    A.globalTrans ∘ B.globalTrans = id ∧ B.globalTrans ∘ A.globalTrans = id

/-- The automaton is nilpotent when `G^n` is constant for some `n ≥ 1`. -/
def CellularAutomaton.IsNilpotent {d : ℕ} {S : Type*} [Finite S]
    (A : CellularAutomaton d S) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ e : Configuration d S, ∀ c, A.globalTrans^[n] c = e

/-- The shift `σᵢ`: the cellular automaton with neighbourhood `(eᵢ)` and the
identity as local rule, where `eᵢ` is the `i`-th unit vector. -/
def CellularAutomaton.shift (d : ℕ) (S : Type*) [Finite S] (i : Fin d) :
    CellularAutomaton d S where
  n := 1
  offsets := fun _ => (Pi.single i (1 : ℤ) : Fin d → ℤ)
  offsets_injective := fun a b _ => Subsingleton.elim a b
  localRule := fun v => v 0

/-- The configuration space `S^(ℤ^d)`, with the product of the discrete
topologies, is compact; every global transition function is continuous and
commutes with the shifts.

Source: J. Kari, "Theory of cellular automata: a survey", _Theoretical
Computer Science_ 334(1–3):3–33, 2005, Sections 2.1, 2.3, 2.4, 2.7 and 3. -/
public theorem_wanted cellularAutomaton_topology_wanted {d : ℕ} {S : Type*}
    [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (A : CellularAutomaton d S) :
    CompactSpace (Configuration d S) ∧
      Continuous A.globalTrans ∧
      (∀ i : Fin d,
        A.globalTrans ∘ (CellularAutomaton.shift d S i).globalTrans =
          (CellularAutomaton.shift d S i).globalTrans ∘ A.globalTrans)

end Cslib.CellularAutomatonWanted
