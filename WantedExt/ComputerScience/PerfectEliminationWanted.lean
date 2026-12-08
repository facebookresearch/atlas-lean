/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination

universe u

namespace SimpleGraph

/-- **Simplicial vertices, perfect elimination orders, and chordal graphs.**
The requested data comprise the simplicial-vertex predicate with its defining specification:
a vertex is simplicial exactly when its neighbors form a clique. The perfect elimination order
and chordal predicates are reused from the existing proved models
`SimpleGraph.IsPerfectEliminationOrder` and `SimpleGraph.IsChordal`: a listing of all vertices
is a perfect elimination order exactly when each vertex is simplicial in the graph induced by
itself and the remaining vertices, and a finite simple graph is chordal exactly when it admits
such an order. The equivalence `Fin n ≃ V` lists each vertex exactly once, and `n = 0`
is allowed.

Source: S. Hack, D. Grund, and G. Goos, *Register Allocation for Programs in SSA-Form*,
Compiler Construction (CC 2006), LNCS 3923, Springer, 2006, pp. 247–262, §3.
<https://compilers.cs.uni-saarland.de/papers/ssara.pdf> -/
public def_wanted perfectEliminationDefinitions :
    Σ' (simplicial : (V : Type u) → SimpleGraph V → V → Prop),
      (∀ (V : Type u) (G : SimpleGraph V) (v : V),
        simplicial V G v ↔ G.IsClique (G.neighborSet v)) ∧
      (∀ (V : Type u) (n : ℕ) (G : SimpleGraph V) (e : Fin n ≃ V),
        G.IsPerfectEliminationOrder e ↔
          ∀ i : Fin n,
            let s : Set V := {v | i ≤ e.symm v}
            simplicial s (G.induce s) ⟨e i, by simp [s]⟩) ∧
      (∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.IsChordal ↔
          ∃ e : Fin (Fintype.card V) ≃ V, G.IsPerfectEliminationOrder e)

end SimpleGraph
