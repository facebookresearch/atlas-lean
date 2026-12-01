/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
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
  *Strategyproof Approximation Mechanisms for Location on Networks*, §2.
-/

namespace MathlibExt.GameTheory.MetricFacilityLocation

open scoped ENNReal NNReal

variable {ι : Type*} {X : Type*}

/-- A **randomized facility-location mechanism** returns a lottery at each report profile. -/
public abbrev Mechanism (ι : Type*) (X : Type*) : Type _ := (ι → X) → PMF X

/-- The **expected cost** of a lottery for an extended nonnegative outcome cost. -/
public noncomputable def expectedCost (p : PMF X) (cost : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' y, p y * cost y

/-- A lottery concentrated at one location has the cost of that location. -/
@[simp] public theorem expectedCost_pure (y : X) (cost : X → ℝ≥0∞) :
    expectedCost (PMF.pure y) cost = cost y := by
  rw [expectedCost, tsum_eq_single y]
  · simp
  · intro z hz
    simp [PMF.pure_apply, hz]

/-- Expectation preserves pointwise inequalities between costs. -/
public theorem expectedCost_mono (p : PMF X) {c d : X → ℝ≥0∞}
    (h : ∀ y, c y ≤ d y) : expectedCost p c ≤ expectedCost p d := by
  apply tsum_le_tsum
  intro y
  change p y * c y ≤ p y * d y
  exact mul_le_mul_of_nonneg_left (h y) zero_le

variable [PseudoMetricSpace X]

/-- Agent `i`'s cost uses their **true location**, not their report. -/
public noncomputable def agentCost (x : ι → X) (i : ι) (p : PMF X) : ℝ≥0∞ :=
  expectedCost p (edist (x i))

/-- The **social cost** of a fixed facility location is the sum of agents' distances. -/
public noncomputable def socialCost [Fintype ι] (x : ι → X) (y : X) : ℝ≥0∞ :=
  ∑ i, edist (x i) y

/-- The **maximum cost** of a fixed facility location is the largest distance to it.
It is zero for an empty electorate. -/
public noncomputable def maxCost [Fintype ι] (x : ι → X) (y : X) : ℝ≥0∞ :=
  Finset.univ.sup fun i => edist (x i) y

/-- The expected maximum cost is bounded by the expected total cost. -/
public theorem expectedMaxCost_le_expectedSocialCost [Fintype ι] (x : ι → X) (p : PMF X) :
    expectedCost p (maxCost x) ≤ expectedCost p (socialCost x) := by
  classical
  apply expectedCost_mono
  intro y
  exact Finset.sup_le fun i hi => by
    change edist (x i) y ≤ ∑ j, edist (x j) y
    exact Finset.single_le_sum (f := fun j => edist (x j) y) (fun _ _ => zero_le) hi

/-- **Strategyproofness** means that no individual misreport decreases their expected cost. -/
public def IsStrategyproof [DecidableEq ι] (f : Mechanism ι X) : Prop :=
  ∀ (x : ι → X) (i : ι) (r : X),
    agentCost x i (f x) ≤ agentCost x i (f (Function.update x i r))

/-- **Strong group strategyproofness** rules out a change in reports by a coalition that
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
  ∀ x, expectedCost (f x) (cost x) ≤ (β : ℝ≥0∞) * (⨅ y, cost x y)

end MathlibExt.GameTheory.MetricFacilityLocation
