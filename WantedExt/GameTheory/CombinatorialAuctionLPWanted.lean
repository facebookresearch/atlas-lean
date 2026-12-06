/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Filter.Extr
public import MathlibExt.GameTheory.MechanismDesign.VCG

/-! # Wanted: combinatorial auction LP relaxation and Walrasian equilibrium -/

@[expose] public section

namespace MathlibExt.GameTheory.CombinatorialAuctionLPWanted

/-- Feasible regions, optimal-solution predicates, and an equilibrium predicate for a
combinatorial auction, together with their defining specifications. -/
structure CombinatorialAuctionData (ι M : Type*) [Fintype ι] [Fintype M]
    [DecidableEq M] (v : ι → Finset M → ℝ) where
  /-- Fractional allocations allowed by the primal LP. -/
  primalFeasible : Set (ι → Finset M → ℝ)
  /-- Optimal solutions of the primal maximization problem. -/
  primalOptimal : (ι → Finset M → ℝ) → Prop
  /-- Utility-price pairs allowed by the dual LP. -/
  dualFeasible : Set ((ι → ℝ) × (M → ℝ))
  /-- Optimal solutions of the dual minimization problem. -/
  dualOptimal : ((ι → ℝ) × (M → ℝ)) → Prop
  /-- Equilibrium allocations and item prices. -/
  isWalrasian : (ι → Finset M) → (M → ℝ) → Prop
  /-- Nonnegative weights and bidder and item capacity constraints. -/
  primalFeasible_iff : ∀ x, x ∈ primalFeasible ↔
    (∀ i S, 0 ≤ x i S) ∧ (∀ i, ∑ S, x i S ≤ 1) ∧
      (∀ j, ∑ i, ∑ S ∈ Finset.univ.filter (j ∈ ·), x i S ≤ 1)
  /-- The primal maximizes fractional social welfare over feasible allocations. -/
  primalOptimal_iff : ∀ x, primalOptimal x ↔ x ∈ primalFeasible ∧
    IsMaxOn (fun y => MathlibExt.GameTheory.MechanismDesign.VCG.welfare
      (fun i (_ : Unit) => ∑ S, y i S * v i S) ()) primalFeasible x
  /-- Nonnegative utilities and prices satisfying every bundle constraint. -/
  dualFeasible_iff : ∀ u p, (u, p) ∈ dualFeasible ↔
    (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ p j) ∧
      (∀ i S, v i S - (∑ j ∈ S, p j) ≤ u i)
  /-- The dual minimizes the sum of bidder utilities and item prices. -/
  dualOptimal_iff : ∀ up, dualOptimal up ↔ up ∈ dualFeasible ∧
    IsMinOn (fun uq => (∑ i, uq.1 i) + (∑ j, uq.2 j)) dualFeasible up
  /-- Disjoint demanded bundles at nonnegative prices, with free unallocated items. -/
  isWalrasian_iff : ∀ A p, isWalrasian A p ↔
    (∀ i k, i ≠ k → Disjoint (A i) (A k)) ∧ (∀ j, 0 ≤ p j) ∧
      (∀ i S, v i S - (∑ j ∈ S, p j) ≤ v i (A i) - (∑ j ∈ A i, p j)) ∧
      (∀ j, (∀ i, j ∉ A i) → p j = 0)

/-- **Combinatorial auction LP relaxation, dual, and Walrasian equilibrium.** For finite
bidders `ι` and items `M` with real bundle valuations `v`, the primal maximizes
`∑ i, ∑ S, x i S * v i S` subject to nonnegative weights and capacity at most one for each
bidder and item. Its objective uses `MathlibExt.GameTheory.MechanismDesign.VCG.welfare`,
with each bidder contributing its weighted bundle values at the single `Unit` alternative.
The dual minimizes `(∑ i, u i) + (∑ j, p j)` subject to nonnegative utilities and prices and
`v i S - ∑ j ∈ S, p j ≤ u i` for every bidder and bundle. A Walrasian equilibrium allocates
pairwise disjoint bundles, has nonnegative item prices, makes every allocated bundle maximize
value minus bundle price, and gives every unallocated item price zero.

All bundle sums and demand comparisons include the empty bundle; demand ties are allowed.
Valuations are arbitrary real functions, with no normalization or monotonicity assumed.
Empty bidder and item types are allowed. Decidable equality on items is used for bundle membership.
The optimal-solution predicates specify the optimization directions without requiring an
optimal solution or an equilibrium to exist.

Source: Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of
*Algorithmic Game Theory*, Cambridge University Press, 2007, §11.3.1, pp. 276–277,
equations (11.3)–(11.9), and §11.3.2, p. 277, Definitions 11.11–11.12. -/
def_wanted combinatorialAuctionLP (ι M : Type*) [Fintype ι] [Fintype M]
    [DecidableEq M] (v : ι → Finset M → ℝ) :
    CombinatorialAuctionData ι M v

end MathlibExt.GameTheory.CombinatorialAuctionLPWanted
