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

/-- Let `X : Ω → ℕ` be measurable, let `μᵢ` be finite measures on `Ω`, and let `wᵢ` be finite
nonnegative weights. For every finite index set `I` and real `s` with `|s| ≤ 1`,
`pgf X (∑ i ∈ I, wᵢ • μᵢ) s = ∑ i ∈ I, wᵢ * pgf X μᵢ s`.
The weights need not sum to one. This extends the binary probability-mixture rule in
I. Adan and J. Resing, *Queueing Systems*, §2.2, p. 12, <https://iadan.win.tue.nl/queueing.pdf>. -/
public theorem pgf_finsetSum_smul_measure {ι : Type*} (I : Finset ι) (μ : ι → Measure Ω)
    [∀ i, IsFiniteMeasure (μ i)] (w : ι → ℝ≥0) {X : Ω → ℕ} (hX : Measurable X)
    {s : ℝ} (hs : |s| ≤ 1) :
    pgf X (∑ i ∈ I, (w i : ℝ≥0∞) • μ i) s =
      ∑ i ∈ I, (w i : ℝ) * pgf X (μ i) s := by
  simp only [pgf_def]
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_pow_of_abs_le_one (μ := μ i) hX hs).smul_measure ENNReal.coe_ne_top)]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

/-- Let `μ` and `ν` be finite measures, `X : Ω → ℕ` measurable, and `q ∈ [0, 1]`. On the real
convergence domain `|s| ≤ 1`, the generating function of `X` under `q • μ + (1 - q) • ν` is
`q * pgf X μ s + (1 - q) * pgf X ν s`. For probability measures this is a mixture of the
component laws, not a choice of component depending on the realized value of `X`.

Source: I. Adan and J. Resing, *Queueing Systems*, §2.2, p. 12,
<https://iadan.win.tue.nl/queueing.pdf>. -/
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
