/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

namespace WantedExt.GraphTheory.RecursiveGraphs

/-- **Recursive graphs.** A recursive graph is a simple undirected graph with vertex set
`V ⊆ ℕ` and edge set `E ⊆ [ℕ]²` whose vertex and edge membership predicates are separately
decidable by multi-stack Turing machines. Here `[ℕ]²` consists of unordered pairs of distinct
natural numbers, and both endpoints of every edge belong to `V`.

Represent the graph by a subgraph `G` of the complete simple graph on `ℕ`, with `V = G.verts`
and `{m, n} ∈ E` represented by `G.Adj m n`. The defining conditions are
`TM2Decidable (fun n : ℕ ↦ n ∈ G.verts)` and
`TM2Decidable (fun p : ℕ × ℕ ↦ G.Adj p.1 p.2)`. Adjacency is symmetric and is false for equal
endpoints or endpoints outside `V`; the two tests run on all natural numbers and all pairs,
respectively.

Source: W. Gasarch, [*A survey of recursive
combinatorics*](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf),
*Handbook of Recursive Mathematics*, vol. 2 (1998), §5.1, Definitions 5.1 and 5.4;
Definition 5.7 gives the two-machine index. Numbering is from the author's copy. -/
public def_wanted IsRecursiveGraph :
    {P : (⊤ : SimpleGraph ℕ).Subgraph → Prop //
      ∀ G, P G ↔
        Cslib.Decidability.TM2Decidable (fun n : ℕ ↦ n ∈ G.verts) ∧
        Cslib.Decidability.TM2Decidable (fun p : ℕ × ℕ ↦ G.Adj p.1 p.2)}

end WantedExt.GraphTheory.RecursiveGraphs
