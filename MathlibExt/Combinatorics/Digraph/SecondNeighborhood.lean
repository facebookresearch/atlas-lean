/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Oriented graphs and second out-neighbourhoods

Set-valued out-neighbourhoods and exact second out-neighbourhoods of a digraph,
their `Set.ncard` sizes, and the oriented-graph predicate (no loops and no pair
of opposite arcs), as used by Seymour's second neighbourhood conjecture and its
variants. The sizes are `Set.ncard`, so they need no finiteness instance and are
`0` on infinite sets.

The definitions here are shared with the Seymour second-neighbourhood statements.
They live in their own namespace because
`MathlibExt.Combinatorics.SimpleGraph.AlonTarsi` already defines a `Finset`-based
`Digraph.outDegree`.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Digraph.SecondNeighborhood

/-- An oriented graph has neither loops nor pairs of oppositely directed
edges. -/
def IsOriented {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, G.Adj u v → ¬ G.Adj v u

/-- The vertices at outward-directed distance one from `v`. -/
def outNeighborhood {V : Type*} (G : Digraph V) (v : V) : Set V :=
  {w | G.Adj v w}

/-- The vertices at minimal outward-directed path distance two from `v`. -/
def secondOutNeighborhood {V : Type*} (G : Digraph V) (v : V) : Set V :=
  {w | (∃ u : V, G.Adj v u ∧ G.Adj u w) ∧ w ≠ v ∧ ¬G.Adj v w}

/-- The number of out-neighbours of `v` (0 when infinite). -/
noncomputable def outDegree {V : Type*} (G : Digraph V) (v : V) : ℕ :=
  (outNeighborhood G v).ncard

/-- The number of second out-neighbours of `v` (0 when infinite). -/
noncomputable def secondOutDegree {V : Type*} (G : Digraph V) (v : V) : ℕ :=
  (secondOutNeighborhood G v).ncard

@[simp]
theorem mem_outNeighborhood {V : Type*} (G : Digraph V) (v w : V) :
    w ∈ outNeighborhood G v ↔ G.Adj v w :=
  Iff.rfl

@[simp]
theorem mem_secondOutNeighborhood {V : Type*} (G : Digraph V) (v w : V) :
    w ∈ secondOutNeighborhood G v ↔
      (∃ u : V, G.Adj v u ∧ G.Adj u w) ∧ w ≠ v ∧ ¬G.Adj v w :=
  Iff.rfl

end Digraph.SecondNeighborhood
