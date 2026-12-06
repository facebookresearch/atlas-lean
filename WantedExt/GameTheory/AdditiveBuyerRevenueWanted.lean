/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.GameTheory.MechanismDesign.AllocationLottery
public import MathlibExt.GameTheory.MechanismDesign.ScalarSellingRevenue
public import MathlibExt.GameTheory.MechanismDesign.SingleParameter
public import MathlibExt.GameTheory.MechanismDesign.VirtualValuation

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign

/-- The sole buyer evaluates a lottery by its expected additive bundle value. -/
noncomputable def additiveBuyerValue (n : ℕ) (v : Fin n → ℝ≥0)
    (L : AllocationLottery (Fin n) Unit) : ℝ :=
  L.expectedValue () (BundleValuation.ofAdditive (fun j => (v j : ℝ))
    (fun j => (v j).coe_nonneg))

/-- Lotteries carry the measurable space induced by their probabilities of whole allocations. -/
@[instance_reducible] def additiveBuyerLotteryMeasurableSpace (n : ℕ) :
    MeasurableSpace (AllocationLottery (Fin n) Unit) :=
  MeasurableSpace.comap
    (fun L : AllocationLottery (Fin n) Unit => fun A : Fin n → Option Unit => L.weights A)
    inferInstance

/-- SREV is the sum of the supremal posted-price revenues of the individual items. -/
noncomputable def additiveBuyerSREV (n : ℕ) (D : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ∑ j, monopolyRevenue (D j)

/-- BREV is the supremal posted-price revenue of the grand bundle under the product law. -/
noncomputable def additiveBuyerBREV (n : ℕ) (D : Fin n → Measure ℝ≥0)
    [∀ j, IsProbabilityMeasure (D j)] : ℝ≥0∞ :=
  monopolyRevenue ((Measure.pi D).map (fun v : Fin n → ℝ≥0 => ∑ j, v j))

/-- REV uses the existing optimum over measurable truthful, individually rational mechanisms. -/
noncomputable def additiveBuyerREV (n : ℕ) (D : Fin n → Measure ℝ≥0)
    [∀ j, IsProbabilityMeasure (D j)] : ℝ≥0∞ :=
  letI := additiveBuyerLotteryMeasurableSpace n
  MeasurableSellingMechanism.optimalRevenue (additiveBuyerValue n) (Measure.pi D)

/-- **Single additive buyer with independent item values: SREV, BREV and REV.**
There are finitely many heterogeneous items, with arbitrary independent nonnegative item
values having probability laws `D j`. Bundle value is the sum of item values, and lottery
value is its expectation. Measurable allocation and payment rules are required so expected
revenue is defined. The existing mechanism type imposes truthfulness and individual
rationality: each truthful outcome maximizes value minus price over the mechanism's menu
and the outside option. Menus may have arbitrary cardinality; lotteries range over whole
allocations, without requiring independent item assignments.

SREV is the sum of each item's supremal nonnegative posted-price revenue. BREV is the
supremal revenue of a nonnegative grand-bundle price. REV, possibly infinite, is the
supremum of signed expected revenues over all these mechanisms; its nonnegative extended
value agrees with the existing positive-part optimum. Posted prices accept at equality,
including atoms; the final identity relates this convention to `SingleParameter.postedPriceAlloc`,
which accepts strictly above the price. Suprema do not assert that a maximizing price exists.

Sources: M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
Optimal Mechanism for an Additive Buyer*, FOCS 2014; Journal of the ACM 67(4) (2020),
[arXiv:1405.6146](https://arxiv.org/abs/1405.6146); S. Hart and N. Nisan, *Approximate Revenue
Maximization with Multiple Items*, Journal of Economic Theory 172 (2017); EC 2012. -/
public theorem_wanted additiveBuyer_revenue_benchmarks (n : ℕ)
    (D : Fin n → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (D j)] :
    letI := additiveBuyerLotteryMeasurableSpace n
    (∀ (v : Fin n → ℝ≥0) (S : Finset (Fin n)),
      (BundleValuation.ofAdditive (fun j => (v j : ℝ))
        (fun j => (v j).coe_nonneg)).value S = ∑ j ∈ S, (v j : ℝ)) ∧
    (∀ (v : Fin n → ℝ≥0) (L : AllocationLottery (Fin n) Unit),
      additiveBuyerValue n v L = ∑ j, L.marginal () j * (v j : ℝ)) ∧
    (∀ (M : MeasurableSellingMechanism (additiveBuyerValue n)) (v w : Fin n → ℝ≥0),
      additiveBuyerValue n v (M.alloc w) - M.payment w ≤
        additiveBuyerValue n v (M.alloc v) - M.payment v ∧
      0 ≤ additiveBuyerValue n v (M.alloc v) - M.payment v) ∧
    (additiveBuyerREV n D : EReal) =
      (⨆ M : MeasurableSellingMechanism (additiveBuyerValue n),
        M.expectedRevenue (Measure.pi D)) ∧
    additiveBuyerSREV n D =
      ∑ j, ⨆ p : ℝ≥0, (p : ℝ≥0∞) * D j (Set.Ici p) ∧
    additiveBuyerBREV n D =
      (⨆ p : ℝ≥0, (p : ℝ≥0∞) *
        (Measure.pi D) {v : Fin n → ℝ≥0 | p ≤ ∑ j, v j}) ∧
    (∀ p x : ℝ≥0, ((postedPrice p).alloc x : ℝ) =
      if p = x then 1 else SingleParameter.postedPriceAlloc (p : ℝ) (x : ℝ))

end MathlibExt.GameTheory.MechanismDesign
