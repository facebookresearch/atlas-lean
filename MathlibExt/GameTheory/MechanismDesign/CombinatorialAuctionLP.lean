/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Pairwise.Basic
public import MathlibExt.GameTheory.MechanismDesign.VCG

/-!
# Combinatorial Auctions

For finite bidder and item types and arbitrary real valuations of bundles, `configurationLP v`
gives the feasible regions and objectives of the configuration LP and its dual. The primal
maximizes fractional welfare; the dual minimizes the sum of bidder utilities and item prices.
`IsWalrasian v A p` says that the bundles in `A` are disjoint and demanded at the nonnegative
item prices `p`, and that unallocated items have price zero. The empty bundle is available to
every bidder. The formulas do not require monotonicity or normalization of valuations.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: §11.3.1, pp. 276–277, equations (11.3)–(11.9),
  and §11.3.2, p. 277, Definitions 11.11–11.12.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-- **Configuration LP data.** The primal and dual feasible regions and objectives, indexed
by bidders `ι` and items `M`. The primal objective is to be maximized and the dual objective
minimized. Use `configurationLP v` for the program of the valuation profile `v`. -/
structure ConfigurationLPData (ι M : Type*) where
  /-- **Primal feasible region.** The permitted fractional allocations. -/
  primalFeasible : Set (ι → Finset M → ℝ)
  /-- **Primal objective.** The fractional welfare to maximize. -/
  primalObjective : (ι → Finset M → ℝ) → ℝ
  /-- **Dual feasible region.** The permitted pairs of bidder utilities and item prices. -/
  dualFeasible : Set ((ι → ℝ) × (M → ℝ))
  /-- **Dual objective.** The sum of utilities and prices to minimize. -/
  dualObjective : ((ι → ℝ) × (M → ℝ)) → ℝ

variable {ι M : Type*}

section LP

variable [Fintype ι] [Fintype M] [DecidableEq M]

/-- **The configuration LP relaxation and its dual.** For finite bidders `ι`, finite items
`M`, and arbitrary real bundle valuations `v`, the primal maximizes `∑ i, ∑ S, x i S * v i S`
over `x ≥ 0`, with `∑ S, x i S ≤ 1` for each bidder and `∑ i, ∑_{S ∋ j} x i S ≤ 1` for
each item `j`. The dual minimizes `(∑ i, u i) + (∑ j, p j)` over nonnegative utilities `u`
and prices `p` with `v i S - (∑ j ∈ S, p j) ≤ u i` for every `i, S`. All bundle quantifiers
and unfiltered bundle sums include the empty bundle, whose price is zero. Empty bidder or
item types are allowed, and no monotonicity or normalization is assumed. See Blumrosen and
Nisan (2007), §11.3.1, equations (11.3)–(11.9). -/
def configurationLP (v : ι → Finset M → ℝ) : ConfigurationLPData ι M where
  primalFeasible := {x | (∀ i S, 0 ≤ x i S) ∧
    (∀ i, ∑ S, x i S ≤ 1) ∧
    (∀ j, ∑ i, ∑ S ∈ Finset.univ.filter (j ∈ ·), x i S ≤ 1)}
  primalObjective x := VCG.welfare (fun i (_ : Unit) => ∑ S, x i S * v i S) ()
  dualFeasible := {up | (∀ i, 0 ≤ up.1 i) ∧ (∀ j, 0 ≤ up.2 j) ∧
    (∀ i S, v i S - (∑ j ∈ S, up.2 j) ≤ up.1 i)}
  dualObjective up := (∑ i, up.1 i) + (∑ j, up.2 j)

/-- **Primal feasibility.** Fractional weights are nonnegative, sum to at most one per bidder,
and the total weight of bundles containing any item is at most one. -/
theorem mem_primalFeasible_iff (v : ι → Finset M → ℝ) (x : ι → Finset M → ℝ) :
    x ∈ (configurationLP v).primalFeasible ↔
      (∀ i S, 0 ≤ x i S) ∧ (∀ i, ∑ S, x i S ≤ 1) ∧
        (∀ j, ∑ i, ∑ S ∈ Finset.univ.filter (j ∈ ·), x i S ≤ 1) :=
  Iff.rfl

/-- **Primal objective evaluation.** For a fixed `x`, the objective is social welfare with
bidder `i` contributing the weighted sum `∑ S, x i S * v i S`. The type `Unit` supplies
the single alternative for evaluating this profile. -/
theorem primalObjective_eq_welfare (v : ι → Finset M → ℝ) (x : ι → Finset M → ℝ) :
    (configurationLP v).primalObjective x =
      VCG.welfare (fun i (_ : Unit) => ∑ S, x i S * v i S) () :=
  rfl

/-- **Dual feasibility.** Utilities and prices are nonnegative, and each bidder utility bounds
its value net of price for every bundle. -/
theorem mem_dualFeasible_iff (v : ι → Finset M → ℝ) (u : ι → ℝ) (p : M → ℝ) :
    (u, p) ∈ (configurationLP v).dualFeasible ↔
      (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ p j) ∧ (∀ i S, v i S - (∑ j ∈ S, p j) ≤ u i) :=
  Iff.rfl

/-- **Dual objective evaluation.** The objective is the sum of all utilities and all prices. -/
theorem dualObjective_eq (v : ι → Finset M → ℝ) (u : ι → ℝ) (p : M → ℝ) :
    (configurationLP v).dualObjective (u, p) = (∑ i, u i) + (∑ j, p j) :=
  rfl

end LP

/-- **Walrasian equilibrium.** For finite bidders and items with arbitrary real valuations `v`,
the allocation `A` assigns pairwise disjoint bundles and prices `p` are nonnegative. Each bidder
`i` weakly prefers `A i` to every bundle `S`, including the empty bundle, by comparing
`v i S - ∑ j ∈ S, p j`; ties are allowed. Every item in no assigned bundle has price zero.
The bundle price for `∅` is zero, but `v i ∅` need not be zero. Empty bidder or item types
are allowed. See Blumrosen and Nisan (2007), §11.3.2, Definitions 11.11–11.12. -/
structure IsWalrasian {ι M : Type*} [Fintype ι] [Fintype M] (v : ι → Finset M → ℝ)
    (A : ι → Finset M) (p : M → ℝ) : Prop where
  /-- **Disjointness.** No item is assigned to two distinct bidders. -/
  disjoint : Set.univ.PairwiseDisjoint A
  /-- **Nonnegative prices.** Each item price is nonnegative. -/
  price_nonneg : ∀ j, 0 ≤ p j
  /-- **Demand.** Each assigned bundle weakly maximizes its bidder's value net of price. -/
  demand : ∀ i S, v i S - (∑ j ∈ S, p j) ≤ v i (A i) - (∑ j ∈ A i, p j)
  /-- **Market clearing.** An item outside every assigned bundle has price zero. -/
  unallocated_price_eq_zero : ∀ j, (∀ i, j ∉ A i) → p j = 0

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
