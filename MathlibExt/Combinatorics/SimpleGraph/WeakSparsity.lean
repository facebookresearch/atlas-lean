/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Weak sparsity of finite graph classes

The forbidden graph is a balanced biclique. `SimpleGraph.Free` uses injective homomorphisms,
so extra edges within either part do not destroy a copy. The members of the class may have
different vertex types; `FinGraph` packages each graph with its finite vertex type.
-/

namespace MetaMathlibExt.FinGraph

/-- **Weak sparsity of a graph class.** A class of finite simple graphs is weakly sparse if
there is a positive integer $t$ such that none of its members contains $K_{t,t}$ as a subgraph.
The same $t$ works for the whole class. Edges inside either part are allowed: it is the presence
of all cross edges between two disjoint sets of $t$ vertices that is forbidden.

Source: Szymon Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023,
[§3.1, p. 13 of the full version](https://arxiv.org/pdf/2302.00352v3#page=14),
where the parameter ranges over the nonnegative integers. -/
@[expose] public def IsWeaklySparse (C : Set FinGraph) : Prop :=
  ∃ t : ℕ, 0 < t ∧ ∀ H ∈ C, (completeBipartiteGraph (Fin t) (Fin t)).Free H.G

end MetaMathlibExt.FinGraph
