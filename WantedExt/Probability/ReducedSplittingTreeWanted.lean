/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.BranchingProcess.SplittingClocks
public import MathlibExt.Probability.BranchingProcess.SplittingScale
public import MathlibExt.Probability.BranchingProcess.StoppedNodeDepths

/-!
# The reduced splitting tree as a coalescent point process

A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1,
pp. 2–6, properties (⋆), Theorem 1 and equations (1)–(4);
https://doi.org/10.1016/j.tpb.2018.04.005. Only the full reduced plane tree is considered.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.ReducedSplitting

namespace WantedExt.Probability.ReducedSplitting

/-- **Lambert's reduced splitting-tree law**, on the observable horizon. From one root at zero,
condition the clock-built tree on having a tip at `T`. Its probabilities on all fixed-length
plane-order rectangles equal those of an independent sequence of positive depths stopped at
its first strict exceedance. The stopping probability is positive. Only depths through `T`
(and total mass above `T`) are identifiable; the law `ν` is not claimed unique beyond `T`.

The measurable nonnegative rates have integrable birth rate on the horizon and integrable
death hazard along each possible birth cohort (no instantaneous killing). The integrated
equation is imposed for these rates. For continuous rates on the relevant calendar/age
triangle the derivative in (3) holds pointwise, one-sided at the endpoints. Uniqueness is on
`[0,T]`, not equality of arbitrary extensions. The one-dimensional density on `(0,T)` is
specified by all its integrals and satisfies `f = F'/F²` almost everywhere there.

The count mass, normalization across all finite strata and integrated oriented likelihood are
proved for the stopped process in `MathlibExt.Probability.ReducedSplitting`. They apply to the
reduced tree via the rectangle identity below, not by postulating its count or its likelihood. -/
public theorem_wanted reducedSplittingTree_isCPP (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ)
    (hT : 0 < T)
    (hb : Measurable (fun u : Icc 0 T => birth u))
    (hm : Measurable (fun p : {p : ℝ × ℝ // p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc 0 p.1} =>
      μ p.val.1 p.val.2))
    (hb0 : ∀ u ∈ Icc 0 T, 0 ≤ birth u)
    (hm0 : ∀ b ∈ Icc 0 T, ∀ v ∈ Icc b T, 0 ≤ μ v (v - b))
    (hbi : IntervalIntegrable birth volume 0 T)
    (hmi : ∀ b ∈ Icc 0 T, IntervalIntegrable (fun v => μ v (v - b)) volume b T) :
    let G := reducedTree birth μ T
    let surv := {u | G u ≠ none}
    MeasurableSet surv ∧ 0 < clockLaw surv ∧
    (∀ᵐ u ∂clockLaw, ∃ D, ∀ d ≥ D, explore birth μ T u d 0 0 0 = G u) ∧
    ∃ (ν : Measure ℝ) (f : ℝ → ℝ),
      let F := inverseTail ν
      IsProbabilityMeasure ν ∧ ν ≪ volume ∧ ν (Iic 0) = 0 ∧ 0 < ν.real (Ioi T) ∧
      Measurable f ∧ (∀ x ∈ Ioo 0 T, 0 ≤ f x) ∧ IntegrableOn f (Ioo 0 T) ∧
      (∀ A, MeasurableSet A → (∫ x in A ∩ Ioo 0 T, f x) = ν.real (A ∩ Iic T)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo 0 T), f x = deriv F x / F x ^ 2) ∧
      (∀ k (B : ℕ → Set ℝ), (∀ i, MeasurableSet (B i)) →
        MeasurableSet (G ⁻¹' treeRectangle k B) ∧
        cond clockLaw surv (G ⁻¹' treeRectangle k B) =
          Measure.infinitePi (fun _ : ℕ => ν) (stoppedCylinder T k B)) ∧
      SolvesIntegratedTail birth μ T F ∧
      (∀ U, SolvesIntegratedTail birth μ T U → EqOn U F (Icc 0 T)) ∧
      ((ContinuousOn birth (Icc 0 T) ∧
        ContinuousOn (Function.uncurry μ) {p : ℝ × ℝ | p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc 0 p.1}) →
        SolvesInverseTail birth μ T F ∧
          ∀ U, SolvesInverseTail birth μ T U → EqOn U F (Icc 0 T)) ∧
      (∀ death : ℝ → ℝ, (∀ b ∈ Icc 0 T, ∀ v ∈ Icc b T, μ v (v - b) = death v) →
        EqOn F (ageIndependentScale birth death T) (Icc 0 T))

end WantedExt.Probability.ReducedSplitting
