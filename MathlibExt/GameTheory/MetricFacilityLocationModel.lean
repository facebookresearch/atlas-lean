/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FacilityLocation
public import MathlibExt.GameTheory.MetricFacilityLocation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Randomized facility location with Borel lotteries

Facility-location mechanisms on a pseudometric space whose lotteries are arbitrary Borel
probability measures: the strategyproofness, group strategyproofness, social-cost approximation
and maximum-cost approximation predicates, with their defining equivalences
(`facilityLocationModel`).

## Main definitions

* `MetricFacilityLocationWanted.Mechanism`: a probability measure for each reported profile.
* `MetricFacilityLocationWanted.agentCost`: an agent's expected distance to the facility.
* `MetricFacilityLocationWanted.IsStrongGroupStrategyproof`: no coalition gains weakly for all
  members and strictly for some.
* `MetricFacilityLocationWanted.facilityLocationModel`: the four predicates.

## Main statements

* `MetricFacilityLocationWanted.isGroupStrategyproof_of_isStrongGroupStrategyproof`: on
  deterministic real-line mechanisms, the stronger coalitional condition implies the all-strict
  one of `FacilityLocation`.

## Implementation notes

* The declarations keep the full names and statements they had in the wanted module
  `WantedExt/GameTheory/MetricFacilityLocationWanted.lean`, so that their pages stay linked;
  hence the namespace `MetricFacilityLocationWanted`. The four others keep their docstrings.
  `facilityLocationModel` names the binders its predicates do not use with a leading `_`, and its
  docstring says so.
* `MathlibExt.GameTheory.MetricFacilityLocation` restricts lotteries to probability mass
  functions; its `socialCost` and `maxCost` are reused here.

## References

* N. Alon, M. Feldman, A. D. Procaccia and M. Tennenholtz, *Strategyproof Approximation
  Mechanisms for Location on Networks*, arXiv:0907.2049v1 (2009), Section 2 (pp. 4–5), the
  version read.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MetricFacilityLocationWanted

open MeasureTheory
open scoped ENNReal NNReal

/-- A randomized mechanism assigns a probability measure to each reported profile. -/
public abbrev Mechanism (ι G : Type*) [MeasurableSpace G] :=
  (ι → G) → ProbabilityMeasure G

/-- The lower integral, under the lottery `μ`, of the distance from agent `i`'s true location
`x i` to the facility. It is the expected distance whenever the distance function is
measurable, as under the Borel σ-algebra. -/
public noncomputable def agentCost {ι G : Type*} [PseudoMetricSpace G]
    [MeasurableSpace G] (x : ι → G) (i : ι) (μ : ProbabilityMeasure G) : ℝ≥0∞ :=
  ∫⁻ y, edist (x i) y ∂(μ : Measure G)

/-- No finite coalition can change its reports, with other reports fixed, so that every member
weakly gains and at least one strictly gains. -/
public def IsStrongGroupStrategyproof {ι G : Type*} [PseudoMetricSpace G]
    [MeasurableSpace G] (f : Mechanism ι G) : Prop :=
  ∀ (x x' : ι → G) (S : Finset ι), (∀ i, i ∉ S → x' i = x i) →
    ¬ ((∀ i ∈ S, agentCost x i (f x') ≤ agentCost x i (f x)) ∧
      ∃ i ∈ S, agentCost x i (f x') < agentCost x i (f x))

/-- On deterministic real-line mechanisms, the weak-all/strict-some condition implies
the prerequisite's all-strict coalitional condition. -/
public theorem isGroupStrategyproof_of_isStrongGroupStrategyproof {ι : Type*}
    (f : FacilityLocation.Mechanism ι)
    (h : IsStrongGroupStrategyproof (fun x => diracProba (f x))) :
    FacilityLocation.IsGroupStrategyproof f := by
  intro x x' S hagree hgain
  obtain ⟨hne, hgains⟩ := hgain
  have hcost (z : ι → ℝ) (i : ι) :
      agentCost x i (diracProba (f z)) = ENNReal.ofReal |f z - x i| := by
    simp [agentCost, diracProba, edist_dist, Real.dist_eq, abs_sub_comm]
  have hlt (i : ι) (hi : i ∈ S) :
      agentCost x i (diracProba (f x')) < agentCost x i (diracProba (f x)) := by
    rw [hcost, hcost]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt (abs_nonneg _) (hgains i hi))).2 (hgains i hi)
  obtain ⟨i, hi⟩ := hne
  exact h x x' S hagree ⟨fun j hj => (hlt j hj).le, i, hi, hlt i hi⟩

/-- **Facility-location mechanisms on a pseudometric space.** The data consist of
the strategyproofness, group strategyproofness, social-cost approximation, and maximum-cost
approximation predicates, with their defining equivalences.

A mechanism maps finitely many agents' reports to an arbitrary Borel probability measure.
An agent's cost is expected distance from their true location. Strategyproofness forbids
profitable unilateral misreports; group strategyproofness forbids coalitional deviations
with weak gains for all members and a strict gain for some member. A factor-$\beta$ approximation
bounds expected social or maximum cost by $\beta$ times the infimum over facility locations,
at every profile. The maximum is taken before expectation.

The electorate and location space are nonempty; the measurable structure is Borel. The four
predicates do not depend on these assumptions, which belong to the model. Nonnegative extended costs
allow infinite expectations, and using an infimum does not assume an optimal location is attained.
The stronger coalitional convention refines the all-strict coalitional condition on deterministic
real-line mechanisms. No incentive or approximation guarantee for an arbitrary mechanism is
asserted.

Sources: Ariel D. Procaccia and Moshe Tennenholtz, *Approximate Mechanism Design without Money*, ACM
Transactions on Economics and Computation (2013) (not read); Noga Alon, Michal Feldman, Ariel D.
Procaccia and Moshe Tennenholtz, *Strategyproof Approximation of the Minimax on Networks*,
Mathematics of Operations Research (2010) (not read; Section 2 of their arXiv preprint 0907.2049,
*Strategyproof Approximation Mechanisms for Location on Networks*, is the version read); James
Schummer and Rakesh V. Vohra, *Mechanism Design without Money*, Algorithmic Game Theory (2007) (not
read). -/
public def facilityLocationModel (ι G : Type*) [Fintype ι] [_hι : Nonempty ι]
    [DecidableEq ι] [PseudoMetricSpace G] [_hG : Nonempty G] [MeasurableSpace G]
    [_hB : BorelSpace G] :
    { strategyproof : Mechanism ι G → Prop //
      ∀ f, strategyproof f ↔
        ∀ (x : ι → G) (i : ι) (r : G),
          agentCost x i (f x) ≤ agentCost x i (f (Function.update x i r)) } ×
    { groupStrategyproof : Mechanism ι G → Prop //
      ∀ f, groupStrategyproof f ↔ IsStrongGroupStrategyproof f } ×
    { approxSocialCost : Mechanism ι G → ℝ≥0 → Prop //
      ∀ f β, approxSocialCost f β ↔
        ∀ x, (∫⁻ y, MetricFacilityLocation.socialCost x y ∂(f x : Measure G)) ≤
          (β : ℝ≥0∞) * (⨅ y, MetricFacilityLocation.socialCost x y) } ×
    { approxMaxCost : Mechanism ι G → ℝ≥0 → Prop //
      ∀ f β, approxMaxCost f β ↔
        ∀ x, (∫⁻ y, MetricFacilityLocation.maxCost x y ∂(f x : Measure G)) ≤
          (β : ℝ≥0∞) * (⨅ y, MetricFacilityLocation.maxCost x y) } :=
  ⟨⟨fun f => ∀ (x : ι → G) (i : ι) (r : G),
      agentCost x i (f x) ≤ agentCost x i (f (Function.update x i r)), fun _ => Iff.rfl⟩,
    ⟨IsStrongGroupStrategyproof, fun _ => Iff.rfl⟩,
    ⟨fun f β => ∀ x, (∫⁻ y, MetricFacilityLocation.socialCost x y ∂(f x : Measure G)) ≤
        (β : ℝ≥0∞) * (⨅ y, MetricFacilityLocation.socialCost x y), fun _ _ => Iff.rfl⟩,
    ⟨fun f β => ∀ x, (∫⁻ y, MetricFacilityLocation.maxCost x y ∂(f x : Measure G)) ≤
        (β : ℝ≥0∞) * (⨅ y, MetricFacilityLocation.maxCost x y), fun _ _ => Iff.rfl⟩⟩

end MathlibExt.GameTheory.MetricFacilityLocationWanted
