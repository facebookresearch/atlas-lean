/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! # Randomized facility location on a pseudometric space

A mechanism maps reports to a discrete probability distribution over facility locations.
Individual costs are expected distances. The maximum-cost objective takes the maximum
before taking the expectation; it is not the maximum of the individual expected costs.

The coalitional condition rules out deviations that weakly benefit every member and strictly
benefit at least one. This is stronger than the all-strict-improvements condition sometimes
called group strategyproofness. Costs are extended nonnegative reals, so the model can also
express the cost of a lottery with unbounded support. The benchmark is an infimum; it need
not be attained in an arbitrary pseudometric space.

## References

* N. Alon, M. Feldman, A. D. Procaccia and M. Tennenholtz,
  *Strategyproof Approximation Mechanisms for Location on Networks*, arXiv:0907.2049
  (2009), §2. Here lotteries are restricted to probability mass functions.
-/

namespace MathlibExt.GameTheory.MetricFacilityLocation

open scoped ENNReal NNReal

variable {ι : Type*} {X : Type*}

/-- A **randomized facility-location mechanism** returns a discrete probability distribution
(a probability mass function) over locations at every report profile. -/
public abbrev Mechanism (ι : Type*) (X : Type*) : Type _ := (ι → X) → PMF X

variable [PseudoMetricSpace X]

/-- Agent `i`'s cost is the expected distance from their **true location**, not their report,
to the facility drawn from the discrete lottery `p`. -/
public noncomputable def agentCost (x : ι → X) (i : ι) (p : PMF X) : ℝ≥0∞ :=
  p.expectENN (edist (x i))

/-- The **social cost** of a fixed facility location is the sum of agents' distances. -/
public noncomputable def socialCost [Fintype ι] (x : ι → X) (y : X) : ℝ≥0∞ :=
  ∑ i, edist (x i) y

/-- The **maximum cost** of a fixed facility location is the largest distance to it.
It is zero for an empty electorate. -/
public noncomputable def maxCost [Fintype ι] (x : ι → X) (y : X) : ℝ≥0∞ :=
  Finset.univ.sup fun i => edist (x i) y

/-- The expected maximum cost is bounded by the expected total cost. -/
public theorem expectedMaxCost_le_expectedSocialCost [Fintype ι] (x : ι → X) (p : PMF X) :
    p.expectENN (maxCost x) ≤ p.expectENN (socialCost x) := by
  classical
  unfold PMF.expectENN
  refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
  exact Finset.sup_le fun i hi => by
    change edist (x i) y ≤ ∑ j, edist (x j) y
    exact Finset.single_le_sum (f := fun j => edist (x j) y) (fun _ _ => zero_le) hi

/-- **Strategyproofness** means that no individual misreport decreases their expected cost. -/
public def IsStrategyproof [DecidableEq ι] (f : Mechanism ι X) : Prop :=
  ∀ (x : ι → X) (i : ι) (r : X),
    agentCost x i (f x) ≤ agentCost x i (f (Function.update x i r))

/-- **Strong group strategyproofness** rules out a change in reports by a finite coalition that
makes all its members weakly better off and at least one strictly better off. -/
public def IsGroupStrategyproof (f : Mechanism ι X) : Prop :=
  ∀ (x x' : ι → X) (S : Finset ι), (∀ i, i ∉ S → x' i = x i) →
    ¬ ((∀ i ∈ S, agentCost x i (f x') ≤ agentCost x i (f x)) ∧
      ∃ i ∈ S, agentCost x i (f x') < agentCost x i (f x))

/-- Strong group strategyproofness implies individual strategyproofness. -/
public theorem isStrategyproof_of_isGroupStrategyproof [DecidableEq ι]
    {f : Mechanism ι X} (h : IsGroupStrategyproof f) : IsStrategyproof f := by
  intro x i r
  by_contra hle
  have hlt := lt_of_not_ge hle
  refine h x (Function.update x i r) {i} (fun j hj => ?_) ⟨?_, i, by simp, hlt⟩
  · exact Function.update_of_ne (by simpa using hj) r x
  · intro j hj
    have hji := Finset.mem_singleton.mp hj
    subst j
    exact hlt.le

/-- A fixed lottery is strongly group strategyproof: reports cannot change it. -/
public theorem isGroupStrategyproof_const (p : PMF X) :
    IsGroupStrategyproof (ι := ι) (fun _ => p) := by
  intro _ _ _ _ h
  obtain ⟨i, _, hi⟩ := h.2
  exact (lt_irrefl _) hi

/-- A mechanism is a **factor-`β` approximation** for an objective if its expected
cost is at most `β` times the deterministic infimum, at every truthful profile.
For the objective use `socialCost` or `maxCost`, respectively. -/
public def IsApproximation (f : Mechanism ι X) (cost : (ι → X) → X → ℝ≥0∞)
    (β : ℝ≥0) : Prop :=
  ∀ x, (f x).expectENN (cost x) ≤ (β : ℝ≥0∞) * (⨅ y, cost x y)

end MathlibExt.GameTheory.MetricFacilityLocation
