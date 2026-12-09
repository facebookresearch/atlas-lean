/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Order.SymmDiff

/-!
# The pressing game on a two-colored graph

A `Position` records a graph and its coloring. A legal `Position.press?` isolates and whitens
a black pivot, flips its neighbors' colors, and complements edges between distinct neighbors.
`Position.Successful` recognizes lists that win by reaching an all-white edgeless position.
`solutionGraph` compares successful lists by the length of a common subsequence. Theorem 7 of
Bixby, Flint and Miklós concerns pairwise connectivity in this graph when the input is a path.
-/

@[expose] public section

namespace PressingGame

/-- **Pressing-game position.** On a vertex type `V`, a position consists of a simple graph with
decidable adjacency and a Boolean coloring; `true` means black and `false` means white.
Source: Bixby–Flint–Miklós, Involve 9(1) (2016), 41–56, doi:10.2140/involve.2016.9.41,
arXiv:1303.6799v1, §2 (the two-colored graph of Definition 3). -/
structure Position (V : Type*) where
  /-- **Underlying graph.** The undirected loopless graph on `V`.
  Source: Bixby–Flint–Miklós, arXiv:1303.6799v1, §2. -/
  graph : SimpleGraph V
  /-- **Vertex color.** `black v = true` means black; `black v = false` means white.
  Source: Bixby–Flint–Miklós, arXiv:1303.6799v1, §2. -/
  black : V → Bool
  /-- **Adjacency decision.** A decision procedure for each proposition `graph.Adj x y`.
  Source: derived here for the executable press. -/
  decAdj : DecidableRel graph.Adj := by infer_instance

/-- **Press at a vertex.** For finite `V` with decidable equality, a press at `v` returns `none`
if `v` is white. Otherwise it returns a position on `V` in which `v` is isolated and white,
every old neighbor of `v` flips color, and adjacency is complemented between each pair of distinct
old neighbors. All other colors and adjacencies are unchanged.
Source: Bixby–Flint–Miklós, Involve 9(1) (2016), 41–56, doi:10.2140/involve.2016.9.41,
arXiv:1303.6799v1, Definition 3. -/
def Position.press? {V : Type*} [Fintype V] [DecidableEq V] (s : Position V) (v : V) :
    Option (Position V) :=
  letI := s.decAdj
  if s.black v then
    let both (x y : V) := s.graph.Adj v x ∧ s.graph.Adj v y
    letI : DecidableRel both := fun x y ↦ inferInstanceAs (Decidable (_ ∧ _))
    let clique := SimpleGraph.fromRel both
    let rest := s.graph.deleteIncidenceSet v
    some {
      graph := symmDiff rest clique
      black := fun w ↦ if w = v then false else if s.graph.Adj v w then !s.black w else s.black w
      decAdj := by dsimp only [symmDiff, rest, clique]; infer_instance }
  else none

/-- **Successful pressing list.** For finite `V` with decidable equality, `xs` succeeds from
`s` exactly when each vertex in the list is black at its turn, and after those presses every
vertex is white and no two vertices are adjacent. The empty list tests the initial position.
Source: Bixby–Flint–Miklós, Involve 9(1) (2016), 41–56, doi:10.2140/involve.2016.9.41,
arXiv:1303.6799v1, §2, valid and successful pressing paths before Theorem 5. -/
def Position.Successful {V : Type*} [Fintype V] [DecidableEq V] (s : Position V) (xs : List V) :
    Prop :=
  match xs.foldlM Position.press? s with
  | none => False
  | some t => (∀ v, t.black v = false) ∧ ∀ v w, ¬ t.graph.Adj v w

/-- **Solution graph.** For a position on finite `V` with decidable equality, vertices are its
successful pressing lists. Distinct lists `x, y` are adjacent exactly when their lengths agree
and there is a (not necessarily contiguous) common sublist `zs` with `x.length ≤ zs.length + 2`.
Source: Bixby–Flint–Miklós, Involve 9(1) (2016), 41–56, doi:10.2140/involve.2016.9.41,
arXiv:1303.6799v1, §3, the metagraph of Theorem 7. -/
def solutionGraph {V : Type*} [Fintype V] [DecidableEq V] (s : Position V) :
    SimpleGraph {xs : List V // s.Successful xs} where
  Adj x y := x ≠ y ∧ x.val.length = y.val.length ∧
    ∃ zs : List V, zs.Sublist x.val ∧ zs.Sublist y.val ∧ x.val.length ≤ zs.length + 2
  symm := ⟨fun _ _ ⟨hne, hlen, zs, hx, hy, hz⟩ ↦
    ⟨hne.symm, hlen.symm, zs, hy, hx, hlen ▸ hz⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end PressingGame
