/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Sublists
public import Mathlib.Order.SymmDiff

/-!
# Pressing paths of a black-and-white path graph

A press keeps the vertex set fixed. In particular, an edgeless all-white graph is a
winning position, whereas an all-white graph with an edge is not.

Source: E. Bixby, T. Flint and I. Miklós, *Proving the pressing game conjecture on linear
graphs*, Involve 9 (2016), 41–56, https://doi.org/10.2140/involve.2016.9.41.
The game and theorem numbering below are from §§2–3 of https://arxiv.org/abs/1303.6799.
-/

@[expose] public section

namespace PressingGame

/-- A simple graph with decidable adjacency and a color at each vertex (`true` means black). -/
structure Position (V : Type*) where
  graph : SimpleGraph V
  black : V → Bool
  decAdj : DecidableRel graph.Adj := by infer_instance

/-- Press a black vertex, or return `none` if the vertex is white. Toggle colors and
edges among its neighbors using the old neighborhood, and isolate and whiten the vertex itself. -/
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

/-- Every press in the list is legal in turn, and the final graph is all white and edgeless. -/
def Position.Successful {V : Type*} [Fintype V] [DecidableEq V] (s : Position V) (xs : List V) :
    Prop :=
  match xs.foldlM Position.press? s with
  | none => False
  | some t => (∀ v, t.black v = false) ∧ ∀ v w, ¬ t.graph.Adj v w

/-- The greatest length of a common order-preserving subsequence of two pressing lists. -/
def lcsLength {V : Type*} [DecidableEq V] (xs ys : List V) : ℕ :=
  (xs.sublists.toFinset ∩ ys.sublists.toFinset).sup List.length

/-- The metagraph of successful lists: a move between distinct lists retains a common
subsequence within two entries of their common length. -/
def solutionGraph {V : Type*} [Fintype V] [DecidableEq V] (s : Position V) :
    SimpleGraph {xs : List V // s.Successful xs} where
  Adj x y := x ≠ y ∧ x.val.length = y.val.length ∧ x.val.length ≤ lcsLength x.val y.val + 2
  symm := ⟨fun x y ⟨hne, hlen, hbound⟩ ↦ by
    refine ⟨hne.symm, hlen.symm, ?_⟩
    simpa only [← hlen, lcsLength, Finset.inter_comm y.val.sublists.toFinset] using hbound⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Bixby–Flint–Miklós, Theorem 7: any two successful pressing lists on a finite
black-and-white path are joined by a walk in the metagraph. This pairwise assertion
does not require the metagraph to have a vertex. -/
public theorem_wanted path_pressing_preconnected (n : ℕ) (black : Fin n → Bool) :
    (solutionGraph { graph := SimpleGraph.pathGraph n, black := black }).Preconnected

end PressingGame
