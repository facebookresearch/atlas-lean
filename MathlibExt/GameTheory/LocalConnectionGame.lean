/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Basic.ENNReal.BigOperators

/-!
# The local connection game

On a finite vertex set, each player buys links from itself to a set of other vertices.
Either endpoint can buy a link; both can subsequently use it. A player pays for its own
purchases and its distances to all vertices in the resulting undirected graph. Costs use
extended nonnegative reals so a disconnected pair still contributes an infinite distance.

The social cost of a profile counts purchases with multiplicity: if both endpoints pay
for a link, both payments count. The network cost of the resulting graph counts that link
once. Both distance terms sum over ordered pairs; the diagonal terms are zero.

## References

* E. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.1, p. 490.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LocalConnection

open scoped NNReal ENNReal
open Finset

variable {V : Type*}

/-- The links bought by a player are a finite set of vertices other than itself. -/
abbrev Strategy (V : Type*) (u : V) := Finset {v : V // v ≠ u}

/-- A purchase profile chooses one set of links for each player. -/
abbrev Profile (V : Type*) := ∀ u : V, Strategy V u

/-- Player `u` pays for the link from `u` to `v` in this profile. -/
def buys (s : Profile V) (u v : V) : Prop :=
  ∃ h : v ≠ u, (⟨v, h⟩ : {w : V // w ≠ u}) ∈ s u

/-- In the network formed by a profile, two vertices are adjacent if either endpoint buys
that link. Buying it twice still creates only one undirected edge. -/
def network (s : Profile V) : SimpleGraph V where
  Adj u v := buys s u v ∨ buys s v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ => by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h rfl
    · exact h rfl⟩

/-- Adjacency in the purchased network means that at least one endpoint paid for the link. -/
@[simp] theorem network_adj_iff (s : Profile V) (u v : V) :
    (network s).Adj u v ↔ buys s u v ∨ buys s v u := Iff.rfl

variable [Fintype V]

/-- The number of link purchases, counting a link twice if both endpoints buy it. -/
def purchaseCount (s : Profile V) : ℕ := ∑ u, (s u).card

/-- The sum of distances from `u` to all vertices, with an infinite value for an unreachable
vertex. The distance from `u` to itself contributes zero. -/
noncomputable def distanceCost (G : SimpleGraph V) (u : V) : ℝ≥0∞ :=
  ∑ v, (G.edist u v : ℝ≥0∞)

/-- The sum of graph distances over all ordered pairs of vertices. -/
noncomputable def totalDistance (G : SimpleGraph V) : ℝ≥0∞ :=
  ∑ u, distanceCost G u

/-- With price `α` per purchased link, a player's cost is that player's payment plus the
sum of distances from that player in the formed graph. -/
noncomputable def playerCost (α : ℝ≥0) (s : Profile V) (u : V) : ℝ≥0∞ :=
  (α : ℝ≥0∞) * (s u).card + distanceCost (network s) u

/-- Social cost is the sum of all players' costs, so it counts every payment even when
both endpoints buy the same link. The distance sum is over ordered pairs. -/
noncomputable def socialCost (α : ℝ≥0) (s : Profile V) : ℝ≥0∞ :=
  ∑ u, playerCost α s u

/-- Social cost is the price times the number of purchases plus the sum of ordered-pair
network distances. This identity also holds for a disconnected network. -/
theorem socialCost_eq (α : ℝ≥0) (s : Profile V) :
    socialCost α s = (α : ℝ≥0∞) * purchaseCount s + totalDistance (network s) := by
  simp only [socialCost, playerCost, sum_add_distrib, purchaseCount, totalDistance, Nat.cast_sum,
    mul_sum]

/-- Network cost charges the edge price once per distinct undirected edge, plus the sum
of distances over ordered pairs. It is infinite when some pair is disconnected. -/
noncomputable def networkCost (α : ℝ≥0) (G : SimpleGraph V) : ℝ≥0∞ :=
  (α : ℝ≥0∞) * Nat.card G.edgeSet + totalDistance G

end MathlibExt.GameTheory.LocalConnection
