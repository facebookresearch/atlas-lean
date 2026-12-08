/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Quantile
public import MathlibExt.Probability.RegularVariation
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability

open Filter MeasureTheory ProbabilityTheory
open MathlibExt.Probability.RegularVariation
open scoped BigOperators Topology ENNReal ProbabilityTheory

namespace WantedExt.Economics

/-- The extended nonnegative risk cone with its origin removed. -/
public abbrev RiskTailCone (d : ℕ) := {x : Fin d → ℝ≥0∞ // x ≠ 0}

/-- The aggregate of a finite family of risks. -/
public def aggregateRisk {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, X i ω

/-- The tail-measure coefficient for conditional tail expectation allocation. -/
public noncomputable def tailAllocationCoefficient {d : ℕ}
    (μ : Measure (RiskTailCone d)) (α : ℝ) (k : Fin d) : ℝ :=
  (((μ {x | 1 < x.val k}).toReal / (α - 1)) +
    ∫ z in (0 : ℝ)..1,
      (μ {x | ENNReal.ofReal z < x.val k ∧ 1 < ∑ i, x.val i}).toReal) /
    (μ {x | 1 < ∑ i, x.val i}).toReal

/-- For nonnegative measurable integrable risks, suppose their joint strict upper tails,
normalized by the first marginal tail, converge to a nonzero function represented by a
tail measure on the extended nonnegative cone. Suppose the first marginal tail is
eventually positive and regularly varying with index `-α`, where `α > 1`.
Then each conditional tail expectation, divided by the aggregate's quantile, tends to
`tailAllocationCoefficient μ α k` as the quantile level increases to one. When this
coefficient is nonzero, the conditional tail expectation is asymptotically equivalent
to the coefficient times the quantile.

The tail-measure convergence is required also on strict upper orthants with omitted
coordinates and positive thresholds on the retained coordinates. This makes explicit
the measure-convergence basis in Assumption 2.1, including coordinate-axis mass that
full strict orthants alone do not determine. The measure is finite away from the origin,
and its mass above aggregate level one is positive. Integrability and eventual marginal
tail positivity make the expectation and tail normalization explicit. All measure
masses converted to real numbers in the coefficient are finite under these conditions.
The quantile is `inf {y | q ≤ P(S ≤ y)}` for `0 < q < 1`; conditioning uses the strict
event `S > VaR`. The limit is through `0 < q < 1`. The normalized conclusion also covers
zero coefficients; ratio-to-one asymptotics are asserted only for nonzero coefficients.

Source: A. V. Asimit, E. Furman, Q. Tang and R. Vernic,
"Asymptotics for risk capital allocations based on conditional tail expectation",
Insurance: Mathematics and Economics 49(3):310–324 (2011), Section 1, Section 2.1,
Assumption 2.1, (2.2)–(2.4) and Theorem 2.1,
https://doi.org/10.1016/j.insmatheco.2011.05.002. -/
public theorem_wanted conditionalTailExpectationAllocation_regularVariation
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin d → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (X i))
    (hNonnegative : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (hIntegrable : ∀ i, Integrable (X i) P)
    (α : ℝ) (hAlpha : 1 < α)
    (H : RiskTailCone d → ℝ) (μ : Measure (RiskTailCone d))
    (hTailPositive : ∀ᶠ t in atTop,
      0 < rightTail (Measure.map (X ⟨0, hd⟩) P) t)
    (hRegularVariation : ∀ a : ℝ, 0 < a →
      Tendsto (fun t : ℝ =>
        rightTail (Measure.map (X ⟨0, hd⟩) P) (t * a) /
          rightTail (Measure.map (X ⟨0, hd⟩) P) t)
        atTop (𝓝 (a ^ (-α))))
    (hJointTail : ∀ x : RiskTailCone d,
      Tendsto (fun t : ℝ =>
        (P {ω | ∀ i, ENNReal.ofReal t * x.val i < ENNReal.ofReal (X i ω)}).toReal /
          rightTail (Measure.map (X ⟨0, hd⟩) P) t)
        atTop (𝓝 (H x)))
    (hNondegenerate : ∃ x, 0 < H x)
    (hRepresentation : ∀ x : RiskTailCone d,
      (μ {y | ∀ i, x.val i < y.val i}).toReal = H x)
    (hOrthantBasis : ∀ (J : Finset (Fin d)) (x : Fin d → ℝ≥0∞),
      J.Nonempty → (∀ i ∈ J, 0 < x i) →
      Tendsto (fun t : ℝ =>
        (P {ω | ∀ i ∈ J, ENNReal.ofReal t * x i < ENNReal.ofReal (X i ω)}).toReal /
          rightTail (Measure.map (X ⟨0, hd⟩) P) t)
        atTop (𝓝 ((μ {y | ∀ i ∈ J, x i < y.val i}).toReal)))
    (hFiniteAway : ∀ r : ℝ, 0 < r →
      μ {x | ENNReal.ofReal r < ∑ i, x.val i} < ⊤)
    (hAggregateMass : 0 < μ {x | 1 < ∑ i, x.val i}) :
    let V : ℝ → ℝ := cdfQuantile (Measure.map (aggregateRisk X) P)
    let A : Fin d → ℝ → ℝ := fun k q =>
      ∫ ω, X k ω ∂P[|{ω | V q < aggregateRisk X ω}]
    ∀ k : Fin d,
      Tendsto (fun q => A k q / V q) (𝓝[Set.Ioo 0 1] 1)
        (𝓝 (tailAllocationCoefficient μ α k)) ∧
      (tailAllocationCoefficient μ α k ≠ 0 →
        Asymptotics.IsEquivalent (𝓝[Set.Ioo 0 1] 1) (A k)
          (fun q => tailAllocationCoefficient μ α k * V q))

end WantedExt.Economics
