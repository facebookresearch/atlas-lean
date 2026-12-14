/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.FlagBettiCycleRank
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open MathlibExt.Topology.TDA MathlibExt.Combinatorics.RationalSimplicialHomologyShared

-- A forest may have many isolated vertices: they must not create negative Betti numbers.
example {n : ℕ} (G : SimpleGraph (Fin n)) (h : G.IsAcyclic) : flagBettiOne G = 0 := by
  rw [flagBettiOne_of_cliqueFree_three G h.cliqueFree_three]
  have hc := h.ncard_edgeSet_add_card_connectedComponent
  change Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Nat.card (Fin n) at hc
  rw [Nat.card_fin] at hc
  omega

-- Even and odd part sizes and the degenerate single-vertex partition use the same theorem.
example : flagBettiOne (balancedFlagGraph 1) = 0 ∧ flagBettiOne (balancedFlagGraph 5) = 2 ∧
    flagBettiOne (balancedFlagGraph 6) = 4 := by
  rw [flagBettiOne_balancedFlagGraph 1 (by decide), flagBettiOne_balancedFlagGraph 5 (by decide),
    flagBettiOne_balancedFlagGraph 6 (by decide)]
  decide

-- If some triangle boundaries are dependent, their number cannot replace their rank.
example {n : ℕ} (G : SimpleGraph (Fin n))
    (h : (boundaryMatrix (flagFaces G) 2).rank < (facesOfCard (flagFaces G) 3).card) :
    (Nat.card G.edgeSet : ℤ) - n + Nat.card G.ConnectedComponent -
        (facesOfCard (flagFaces G) 3).card < flagBettiOne G := by
  rw [flagBettiOne_eq_edges_sub_boundaryRank]
  omega
