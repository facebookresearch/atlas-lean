/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SelfishRouting
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Wanted: priced Wardrop equilibrium with reservation utility

Finitely many parallel links with real-valued latencies continuous and
nondecreasing on `[0, ∞)` and nonnegative per-unit prices, serving a mass `d`
of nonatomic users who each value transmission at the reservation utility `R`.
A flow is a priced Wardrop equilibrium when every used link has minimal
effective cost `ℓᵢ(xᵢ) + pᵢ`, this cost is at most `R`, and all demand
transmits whenever some link is strictly cheaper than opting out. Social
surplus is transmitted value minus latency, provider profit is total payments,
and consumer surplus is the difference.

The equilibrium is the Wardrop equilibrium of the one-commodity routing
instance with one extra path of constant cost `R` carrying the unmet demand.

## References

* Asuman Ozdaglar and R. Srikant, "Incentives and Pricing in Communications
  Networks", Algorithmic Game Theory, Cambridge University Press, 2007.
* Daron Acemoglu and Asuman Ozdaglar, "Competition and Efficiency in Congested
  Markets", Mathematics of Operations Research 32(1) (2007), 1–31.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PricedWardropWanted

open Finset MathlibExt.GameTheory.SelfishRouting

/-- Parallel links with an outside option as a one-commodity routing instance.
Each real link `i` is a one-edge path with latency `ℓ i` shifted by its price
`p i`; the extra path `none` has constant latency `R` and carries demand that
declines to transmit. -/
public def pricedInstanceWithOutside {ι : Type*} (ℓ : ι → ℝ → ℝ) (p : ι → ℝ)
    (R : ℝ) : RoutingInstance (Option ι) Unit (Option ι) where
  commodity _ := ()
  edges j := {j}
  latency j t := j.elim R (fun i => ℓ i t + p i)

/-- A link flow `x` with unmet demand `d - ∑ i, x i` on the outside option. -/
public def pricedFlowWithOutside {ι : Type*} [Fintype ι] (d : ℝ) (x : ι → ℝ) :
    Option ι → ℝ :=
  fun j => j.elim (d - ∑ i, x i) x

/-- **Priced Wardrop equilibrium with reservation utility.** The latencies are
continuous and nondecreasing on `[0, ∞)`, prices are nonnegative, and the
augmented flow is feasible for demand `d` and Wardrop on the instance with the
outside option. -/
public def IsPricedWardrop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (d R : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) ∧
  (∀ i, MonotoneOn (ℓ i) (Set.Ici 0)) ∧
  (∀ i, 0 ≤ p i) ∧
  (pricedInstanceWithOutside ℓ p R).IsFeasible (fun _ => d)
    (pricedFlowWithOutside d x) ∧
  (pricedInstanceWithOutside ℓ p R).IsWardrop (pricedFlowWithOutside d x)

/-- **Social surplus of a parallel-link flow.** Transmitted value `R` per unit
minus the latency cost on each link. -/
public noncomputable def socialSurplus {ι : Type*} [Fintype ι]
    (ℓ : ι → ℝ → ℝ) (R : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, x i * (R - ℓ i (x i))

/-- **Provider profit of a parallel-link flow.** Total payments collected at
the per-unit prices. -/
public noncomputable def providerProfit {ι : Type*} [Fintype ι] (p x : ι → ℝ) :
    ℝ :=
  ∑ i, x i * p i

/-- **Consumer surplus of a parallel-link flow.** Social surplus minus provider
profit: transmitted value less both latency and payments. -/
public noncomputable def consumerSurplus {ι : Type*} [Fintype ι]
    (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R : ℝ) (x : ι → ℝ) : ℝ :=
  socialSurplus ℓ R x - providerProfit p x

/-- **Priced Wardrop equilibrium and surplus formulas.** On finitely many
parallel links, the augmented equilibrium holds exactly when flows are
nonnegative with total at most `d`, every used link has minimal effective cost
and cost at most `R`, and all demand transmits whenever some link is strictly
cheaper than `R`; social surplus is `R` times transmitted flow minus total
latency, provider profit is price times flow summed over links, and consumer
surplus weights each link's margin below `R` by its flow.

The strict-cheaper condition is stated with `∃`, which is the page's minimum
formulation on nonempty finite links and vacuous when there are no links.
Finiteness is the source's setting; `DecidableEq` is a Lean encoding
requirement with no mathematical content.

Sources: Ozdaglar and Srikant, "Incentives and Pricing in Communications
Networks", Algorithmic Game Theory, Cambridge University Press, 2007; Acemoglu
and Ozdaglar, "Competition and Efficiency in Congested Markets", Mathematics of
Operations Research, 2007. -/
public theorem_wanted isPricedWardrop_characterization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (d R : ℝ) (x : ι → ℝ) :
    (IsPricedWardrop ℓ p d R x ↔
      (∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) ∧
      (∀ i, MonotoneOn (ℓ i) (Set.Ici 0)) ∧
      (∀ i, 0 ≤ p i) ∧
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d ∧
      (∀ i, 0 < x i →
        (∀ j, ℓ i (x i) + p i ≤ ℓ j (x j) + p j) ∧ ℓ i (x i) + p i ≤ R) ∧
      ((∃ j, ℓ j (x j) + p j < R) → (∑ i, x i) = d)) ∧
    socialSurplus ℓ R x = R * (∑ i, x i) - ∑ i, x i * ℓ i (x i) ∧
    providerProfit p x = ∑ i, p i * x i ∧
    consumerSurplus ℓ p R x = ∑ i, x i * (R - (ℓ i (x i) + p i))

end MathlibExt.GameTheory.PricedWardropWanted
