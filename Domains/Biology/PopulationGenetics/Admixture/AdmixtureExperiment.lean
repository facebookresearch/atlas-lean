/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Admixture.PrefixConsistency
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

/-! # Statistical experiments for diploid admixture

Independence is on individual-marker cells, not on identically distributed
rows, markers, or pairs of estimated factors.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1, Theorem 1 and Corollary 5.10.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace Domains.Biology.PopulationGenetics.AdmixtureMLE

/-- An independent diploid array with the truth's cellwise binomial probabilities.
Counting observations take values in `Fin 3`; the outcome space has its usual
measurable singletons.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1 and Remark 2.2. -/
structure Experiment (Ω K : Type*) [MeasurableSpace Ω] [Fintype K] (μ : Measure Ω)
    (truth : Factors ℕ ℕ K) where
  observe : ℕ × ℕ → Ω → Fin 3
  measurable_observe : ∀ i, Measurable (observe i)
  independent : iIndepFun observe μ
  probability_cell : ∀ i j x, μ {ω | observe (i,j) ω = x} =
    ENNReal.ofReal (genotypeMass (success truth i j) x)

/-- The observed genotype rectangle at a sample point.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
def observations {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] {μ : Measure Ω}
    {truth : Factors ℕ ℕ K} (e : Experiment Ω K μ truth) (n m : ℕ) (ω : Ω) :
    Fin n → Fin m → Fin 3 := fun i j => e.observe (i,j) ω

/-- Every samplewise fit maximizes the valid finite-rectangle likelihood.
Measurability is stated on coordinates and does not choose a tie-breaking rule.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1 and Theorem 1. -/
structure RectangleMLE {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] {μ : Measure Ω}
    {truth : Factors ℕ ℕ K} (e : Experiment Ω K μ truth) where
  fit : ∀ n m : ℕ, Ω → Factors (Fin n) (Fin m) K
  measurable_Q : ∀ n m i k, Measurable fun ω => (fit n m ω).Q i k
  measurable_P : ∀ n m k j, Measurable fun ω => (fit n m ω).P k j
  optimal : ∀ n m ω, IsMLE (fit n m ω) (observations e n m ω)

/-- Twice the Bernoulli KL divergence, which is the divergence between the
corresponding diploid laws. A true positive mass against a model zero gives
infinity; a true zero contributes zero. Only parameters in `[0,1]` are used.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, proof of Theorem 1 and (AU). -/
noncomputable def diploidKL (truth candidate : ℝ) : ℝ≥0∞ :=
  if (0 < truth ∧ candidate = 0) ∨ (truth < 1 ∧ candidate = 1) then ∞ else
    ENNReal.ofReal (2 * (truth * Real.log (truth / candidate) +
      (1 - truth) * Real.log ((1 - truth) / (1 - candidate))))

/-- Valid ancestry rows when marker frequencies are fixed.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.10. -/
def OnSimplex {K : Type*} [Fintype K] (q : K → ℝ) : Prop :=
  (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1

/-- For known frequencies, each other valid ancestry has a strictly positive
limiting average diploid KL divergence. Infinity is allowed when the true law
charges an outcome assigned zero probability by the candidate.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.10, condition (AU). -/
def AverageUnique {K : Type*} [Fintype K] (P : K → ℕ → ℝ) (q₀ : K → ℝ) : Prop :=
  ∀ q, OnSimplex q → q ≠ q₀ → ∃ L : ℝ≥0∞, 0 < L ∧
    Tendsto (fun m : ℕ => (∑ j ∈ Finset.range m,
      diploidKL (∑ k, q₀ k * P k j) (∑ k, q k * P k j)) / (m : ℝ≥0∞)) atTop (𝓝 L)

end Domains.Biology.PopulationGenetics.AdmixtureMLE
