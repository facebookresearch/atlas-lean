/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction

/-! # Probability generating functions of mixtures of laws -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a measurable `X : Ω → ℕ` and a finite measure `ν` on `Ω`, the probability generating
function is `pgf X ν s = ∫ ω, s ^ X ω ∂ν`; the interval `[-1, 1]` guarantees integrability.
Let `μᵢ` be a finite measure on `Ω` for every index `i : ι` and `wᵢ` a finite nonnegative
real weight. For any finite index set `I : Finset ι` (including the empty set) and any real `s`
with `|s| ≤ 1`,
`pgf X (∑ i ∈ I, wᵢ • μᵢ) s = ∑ i ∈ I, wᵢ * pgf X μᵢ s`.
Neither the component measures nor the weights are required to be normalized. This extends
the binary probability-law mixture rule in I. Adan and J. Resing, *Queueing Systems*,
§2.2, p. 12, <https://iadan.win.tue.nl/queueing.pdf>, to finite sums of finite measures. -/
public theorem pgf_finsetSum_smul_measure {ι : Type*} (I : Finset ι) (μ : ι → Measure Ω)
    [∀ i, IsFiniteMeasure (μ i)] (w : ι → ℝ≥0) {X : Ω → ℕ} (hX : Measurable X)
    {s : ℝ} (hs : |s| ≤ 1) :
    pgf X (∑ i ∈ I, (w i : ℝ≥0∞) • μ i) s =
      ∑ i ∈ I, (w i : ℝ) * pgf X (μ i) s := by
  simp only [pgf_def]
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_pow_of_abs_le_one (μ := μ i) hX hs).smul_measure ENNReal.coe_ne_top)]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

/-- For a measurable `X : Ω → ℕ` and finite `ν` on `Ω`, `pgf X ν s = ∫ ω, s ^ X ω ∂ν`; the
interval `[-1, 1]` guarantees integrability. For any two finite measures `μ` and `ν` on `Ω`,
a weight `q ∈ [0, 1]`, and real `s` with `|s| ≤ 1`, the generating function under
`q • μ + (1 - q) • ν` is `q * pgf X μ s + (1 - q) * pgf X ν s`. The weights sum to one;
the measures need not. When both measures are probabilities this is a mixture of laws,
not a choice that depends on the realized value of `X`.

I. Adan and J. Resing, *Queueing Systems*, §2.2, p. 12,
<https://iadan.win.tue.nl/queueing.pdf>, state the binary probability-law rule. The identity
here also holds for unnormalized finite measures. -/
public theorem pgf_convexMixture {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℕ} (hX : Measurable X) {s : ℝ} (hs : |s| ≤ 1) (q : ℝ≥0) (hq : q ≤ 1) :
    pgf X ((q : ℝ≥0∞) • μ + ((1 - q : ℝ≥0) : ℝ≥0∞) • ν) s =
      (q : ℝ) * pgf X μ s + (1 - (q : ℝ)) * pgf X ν s := by
  have hμ : Integrable (fun ω => s ^ X ω) ((q : ℝ≥0∞) • μ) :=
    (integrable_pow_of_abs_le_one (μ := μ) hX hs).smul_measure ENNReal.coe_ne_top
  have hν : Integrable (fun ω => s ^ X ω) (((1 - q : ℝ≥0) : ℝ≥0∞) • ν) :=
    (integrable_pow_of_abs_le_one (μ := ν) hX hs).smul_measure ENNReal.coe_ne_top
  simp only [pgf_def, integral_add_measure hμ hν, integral_smul_measure, ENNReal.coe_toReal,
    NNReal.coe_sub hq, NNReal.coe_one, smul_eq_mul]

end MathlibExt.Probability
