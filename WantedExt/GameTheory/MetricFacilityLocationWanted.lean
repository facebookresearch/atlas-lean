/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FacilityLocation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace MathlibExt.GameTheory.MetricFacilityLocationWanted

open MeasureTheory
open scoped ENNReal NNReal

/-- A randomized mechanism assigns a probability measure to each reported profile. -/
public abbrev Mechanism (ι G : Type*) [MeasurableSpace G] :=
  (ι → G) → ProbabilityMeasure G

/-- Expected distance from the true location of an agent to the facility. -/
public noncomputable def agentCost {ι G : Type*} [PseudoMetricSpace G]
    [MeasurableSpace G] (x : ι → G) (i : ι) (μ : ProbabilityMeasure G) : ℝ≥0∞ :=
  ∫⁻ y, edist (x i) y ∂(μ : Measure G)

/-- Social cost at a fixed facility location. -/
public noncomputable def socialCost {ι G : Type*} [Fintype ι] [PseudoMetricSpace G]
    (x : ι → G) (y : G) : ℝ≥0∞ :=
  ∑ i, edist (x i) y

/-- Maximum cost at a fixed facility location. -/
public noncomputable def maxCost {ι G : Type*} [Fintype ι] [PseudoMetricSpace G]
    (x : ι → G) (y : G) : ℝ≥0∞ :=
  Finset.univ.sup fun i => edist (x i) y

/-- No coalition can weakly improve all its members' costs and strictly improve one. -/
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

/-- **Facility-location mechanisms on a pseudometric space.** The wanted data consist of
the strategyproofness, group strategyproofness, social-cost approximation, and maximum-cost
approximation predicates, with their defining equivalences.

A mechanism maps finitely many agents' reports to an arbitrary Borel probability measure.
An agent's cost is expected distance from their true location. Strategyproofness forbids
profitable unilateral misreports; group strategyproofness forbids coalitional deviations
with weak gains for all members and a strict gain for some member. A factor-`β` approximation
bounds expected social or maximum cost by `β` times the infimum over facility locations,
at every profile. The maximum is taken before expectation.

The electorate and location space are nonempty; the measurable structure is Borel.
Nonnegative extended costs allow infinite expectations, and using an infimum does not
assume an optimal location is attained. The stronger coalitional convention refines
`FacilityLocation.IsGroupStrategyproof` on deterministic real-line mechanisms, as proved
above. No incentive or approximation guarantee for an arbitrary mechanism is asserted.

Sources: Ariel D. Procaccia and Moshe Tennenholtz, *Approximate Mechanism Design without
Money*, ACM Transactions on Economics and Computation (2013); Noga Alon, Michal Feldman,
Ariel D. Procaccia and Moshe Tennenholtz, *Strategyproof Approximation of the Minimax on
Networks*, Mathematics of Operations Research (2010); James Schummer and Rakesh V. Vohra,
*Mechanism Design without Money*, Algorithmic Game Theory (2007). -/
public def_wanted facilityLocationModel (ι G : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [PseudoMetricSpace G] [Nonempty G] [MeasurableSpace G] [BorelSpace G] :
    { strategyproof : Mechanism ι G → Prop //
      ∀ f, strategyproof f ↔
        ∀ (x : ι → G) (i : ι) (r : G),
          agentCost x i (f x) ≤ agentCost x i (f (Function.update x i r)) } ×
    { groupStrategyproof : Mechanism ι G → Prop //
      ∀ f, groupStrategyproof f ↔ IsStrongGroupStrategyproof f } ×
    { approxSocialCost : Mechanism ι G → ℝ≥0 → Prop //
      ∀ f β, approxSocialCost f β ↔
        ∀ x, (∫⁻ y, socialCost x y ∂(f x : Measure G)) ≤
          (β : ℝ≥0∞) * (⨅ y, socialCost x y) } ×
    { approxMaxCost : Mechanism ι G → ℝ≥0 → Prop //
      ∀ f β, approxMaxCost f β ↔
        ∀ x, (∫⁻ y, maxCost x y ∂(f x : Measure G)) ≤
          (β : ℝ≥0∞) * (⨅ y, maxCost x y) }

end MathlibExt.GameTheory.MetricFacilityLocationWanted
