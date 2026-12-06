/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairConnectionGame

namespace MetaMathlibExt

open MathlibExt.GameTheory.FairConnection

@[expose] public section

/-- **The social optimum of a fair connection game.** On a finite network with nonnegative
edge costs, each player chooses a simple source-to-sink route. Edge labels preserve parallel
edges, and a bidirectional edge is one resource for both traversal directions.
`G.toFairCostSharing` splits each used edge's cost equally among its users, and its
`networkCost` is the construction cost of the union of the chosen routes.

Assuming every terminal pair admits a route, a social optimum is attained. A profile is
socially optimal exactly when its used-edge union is a minimum-cost feasible subnetwork
connecting all terminal pairs. In an undirected network this is the Steiner-forest
optimization problem; in a directed network feasibility respects source-to-sink direction.

Sources: E. Anshelevich et al., "The Price of Stability for Network Design with Fair Cost
Allocation", SIAM J. Comput. 38(4) (2008), 1602–1623, §§1–2; É. Tardos and T. Wexler,
"Network Formation Games and the Potential Function Method", in *Algorithmic Game Theory*,
Cambridge University Press (2007). Finiteness and terminal connectivity ensure attainment. -/
public theorem_wanted fairConnectionGame_optimum_iff_minimum_feasible_subnetwork
    (I V E : Type*) [Fintype I] [Finite V] [Fintype E] [DecidableEq E]
    (G : Game I V E) (hconnect : ∀ i, Nonempty (G.Strategy i)) :
    (∃ s : G.Profile, ∀ t : G.Profile,
      G.toFairCostSharing.networkCost s ≤ G.toFairCostSharing.networkCost t) ∧
    ∀ s : G.Profile,
      (∀ t : G.Profile,
        G.toFairCostSharing.networkCost s ≤ G.toFairCostSharing.networkCost t) ↔
      G.IsFeasible (G.usedEdges s) ∧
        ∀ F : Finset E, G.IsFeasible F →
          G.subnetworkCost (G.usedEdges s) ≤ G.subnetworkCost F

end

end MetaMathlibExt
