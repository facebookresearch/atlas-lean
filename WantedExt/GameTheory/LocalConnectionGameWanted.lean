/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.LocalConnectionGame

/-!
# The local connection (network creation) game

Defining equations of the local connection (network creation) game: the formed graph,
player costs, social cost and network cost, with every right-hand side written in
primitive terms.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory.LocalConnection
open scoped NNReal ENNReal

/-- **The local connection (network creation) game.** On a finite vertex set `V` with edge
price `α ≥ 0`, each vertex `u` chooses a set `s u` of other vertices to which it buys
edges. The formed graph joins `u` and `v` when either endpoint buys the link. Vertex `u`
pays the edge price times its number of bought links plus its summed `SimpleGraph.edist`
distances in the formed graph, infinite when some vertex is unreachable. The social cost
is the sum of all players' costs: the edge price times the number of bought links, counted
with multiplicity, plus the summed distances over ordered pairs. The network cost of a
graph charges the edge price once per undirected edge plus the summed distances over
ordered pairs.

The game's components are the declarations of
`MathlibExt.GameTheory.LocalConnectionGame` (`Profile`, `network`, `buys`, `playerCost`,
`socialCost`, `networkCost`); this statement bundles the page's defining equations over
them, with each right-hand side written in primitive terms (`SimpleGraph.edist`, which is
`⊤` for disconnected pairs, and the purchase-profile membership). Costs take values in
`ℝ≥0∞`, so the game is stated in its native cost type rather than as a real-valued
strategic game.

Sources: Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function
Method", Algorithmic Game Theory, Cambridge University Press, 2007; Alex Fabrikant et al.,
"On a Network Creation Game", Proceedings of the Twenty-Second Annual Symposium on
Principles of Distributed Computing, 2003. -/
public theorem_wanted localConnectionGame_spec {V : Type*} [Fintype V]
    (α : ℝ≥0) (s : Profile V) (H : SimpleGraph V) :
    (∀ u v : V, (network s).Adj u v ↔ buys s u v ∨ buys s v u) ∧
    (∀ u v : V, buys s u v ↔ ∃ h : v ≠ u, (⟨v, h⟩ : {w : V // w ≠ u}) ∈ s u) ∧
    (∀ u : V, playerCost α s u
      = (α : ℝ≥0∞) * (s u).card + ∑ v, ((network s).edist u v : ℝ≥0∞)) ∧
    (socialCost α s = ∑ u, playerCost α s u) ∧
    (socialCost α s
      = (α : ℝ≥0∞) * (∑ u, (s u).card) + ∑ u, ∑ v, (((network s).edist u v : ℝ≥0∞))) ∧
    (networkCost α H
      = (α : ℝ≥0∞) * Nat.card H.edgeSet + ∑ u, ∑ v, ((H.edist u v : ℝ≥0∞)))

end

end MetaMathlibExt
