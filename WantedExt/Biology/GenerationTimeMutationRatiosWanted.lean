/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Haldane

@[expose] public section

namespace WantedExt.Biology.GenerationTimeMutationRatiosWanted

open ProbabilityTheory MathlibExt.Probability
open scoped NNReal ENNReal

/-- Real parental age coefficients for one mutation type, fitted by maximum likelihood
from parent–offspring trios. The Poisson parameters are the resulting affine means;
nonnegativity is required of those means, rather than separately of each coefficient. -/
structure MutationType where
  paternalSlope : ℝ
  maternalSlope : ℝ
  paternalIntercept : ℝ
  maternalIntercept : ℝ

def paternalMean (c : MutationType) (Gp : ℝ) : ℝ :=
  c.paternalSlope * Gp + c.paternalIntercept

def maternalMean (c : MutationType) (Gm : ℝ) : ℝ :=
  c.maternalSlope * Gm + c.maternalIntercept

def totalMean (c : MutationType) (Gp Gm : ℝ) : ℝ :=
  paternalMean c Gp + maternalMean c Gm

/-- Real expectation of a Poisson count. Negative inputs are truncated by `toNNReal`;
the mean interpretation below requires a nonnegative input. -/
noncomputable def poissonExpectedCount (μ : ℝ) : ℝ :=
  (GaltonWatson.mean (poissonMeasure μ.toNNReal)).toReal

theorem poissonExpectedCount_eq (μ : ℝ) (hμ : 0 ≤ μ) : poissonExpectedCount μ = μ := by
  rw [poissonExpectedCount,
    MathlibExt.Biology.PopulationGenetics.Haldane.mean_poissonMeasure,
    ENNReal.coe_toReal, Real.toNNReal_of_nonneg hμ]
  rfl

/-- Ratio of expected counts, with totalized real division. Its interpretation as an
observed mutation-type ratio requires nonnegative means and a positive denominator. -/
noncomputable def expectedRatio (c₁ c₂ : MutationType) (Gp Gm : ℝ) : ℝ :=
  totalMean c₁ Gp Gm / totalMean c₂ Gp Gm

def LinearConstraint (c₁ c₂ : MutationType) (R Gp Gm : ℝ) : Prop :=
  (c₁.paternalSlope - R * c₂.paternalSlope) * Gp +
    (c₁.maternalSlope - R * c₂.maternalSlope) * Gm =
      R * (c₂.paternalIntercept + c₂.maternalIntercept) -
        (c₁.paternalIntercept + c₁.maternalIntercept)

noncomputable def inferenceDenominator (c₁ c₂ : MutationType) (R γ : ℝ) : ℝ :=
  γ * (c₁.paternalSlope - R * c₂.paternalSlope) +
    (c₁.maternalSlope - R * c₂.maternalSlope)

/-- Algebraically inferred maternal age. A nonzero inference denominator gives uniqueness
of the linear solution; admissibility and positivity of the count denominator are separate. -/
noncomputable def inferredMaternalAge (c₁ c₂ : MutationType) (R γ : ℝ) : ℝ :=
  (R * (c₂.paternalIntercept + c₂.maternalIntercept) -
    (c₁.paternalIntercept + c₁.maternalIntercept)) / inferenceDenominator c₁ c₂ R γ

/-- All observed pairs share parental ages, nonnegative Poisson means, and positive
ratio denominators. `pairs i` specifies the numerator and denominator mutation types. -/
def CompatibleAges {K I : Type*} (c : K → MutationType) (pairs : I → K × K)
    (observed : I → ℝ) (Gp Gm : ℝ) : Prop :=
  (∀ k : K, 0 ≤ paternalMean (c k) Gp ∧ 0 ≤ maternalMean (c k) Gm) ∧
    (∀ i : I, 0 < totalMean (c (pairs i).2) Gp Gm ∧
      expectedRatio (c (pairs i).1) (c (pairs i).2) Gp Gm = observed i)

/-- Explanation by age changes alone at fixed fitted coefficients and a fixed parental
age relationship. The plausible range is supplied by the caller. `Gp = γ * Gm` agrees
with `Gp / Gm = γ` when `Gm ≠ 0`. -/
def GenerationTimeExplanation {K I : Type*} (c : K → MutationType) (pairs : I → K × K)
    (observed : I → ℝ) (plausible : Set (ℝ × ℝ)) (γ : ℝ) : Prop :=
  ∃ Gp Gm : ℝ, (Gp, Gm) ∈ plausible ∧ Gp = γ * Gm ∧
    CompatibleAges c pairs observed Gp Gm

/-- **Generation time inferred from mutation-type ratios.** Poisson contributions have
their specified affine means. With a positive count denominator, an observed ratio is
equivalent to the linear age constraint. At `Gp = γ * Gm`, a nonzero inference denominator
gives exactly one linear solution, with maternal age `inferredMaternalAge` and paternal
age `γ` times that value. This algebraic solution need not be admissible.

Joint explanation requires the same ages for every observed pair. At fixed `γ`, the ratio
spectrum lies on the curve parametrized by maternal age. Disagreeing inferred maternal
ages, or an inferred parental-age pair outside the supplied plausible range, exclude an
explanation by generation-time change alone. The joint linear characterization also
excludes explanation whenever no admissible pair in that range satisfies all constraints.
No numerical plausible-age bounds or coefficient-estimation guarantees are asserted.

Source: Z. Gao, Y. Zhang, N. Cramer, M. Przeworski and P. Moorjani,
"Limited role of generation time changes in driving the evolution of the mutation spectrum
in humans", eLife 12 (2023), e81188, https://doi.org/10.7554/eLife.81188,
Results (Figures 3–4) and Methods, "Estimation of parental age effects on DNM counts and
ratios" and "Inference of generation time corresponding to the observed polymorphism ratios".
-/
theorem_wanted generation_time_from_mutation_ratios {K I : Type*}
    (c : K → MutationType) (pairs : I → K × K) (observed : I → ℝ)
    (plausible : Set (ℝ × ℝ)) (γ : ℝ) :
    (∀ (k : K) (Gp Gm : ℝ),
      0 ≤ paternalMean (c k) Gp → 0 ≤ maternalMean (c k) Gm →
      poissonExpectedCount (paternalMean (c k) Gp) = paternalMean (c k) Gp ∧
        poissonExpectedCount (maternalMean (c k) Gm) = maternalMean (c k) Gm) ∧
    (∀ (k₁ k₂ : K) (R Gp Gm : ℝ), 0 < totalMean (c k₂) Gp Gm →
      (expectedRatio (c k₁) (c k₂) Gp Gm = R ↔
        LinearConstraint (c k₁) (c k₂) R Gp Gm)) ∧
    (∀ (k₁ k₂ : K) (R : ℝ), inferenceDenominator (c k₁) (c k₂) R γ ≠ 0 →
      (∃! ages : ℝ × ℝ, ages.1 = γ * ages.2 ∧
        LinearConstraint (c k₁) (c k₂) R ages.1 ages.2) ∧
      (∀ Gp Gm : ℝ,
        (Gp = γ * Gm ∧ LinearConstraint (c k₁) (c k₂) R Gp Gm) ↔
          Gm = inferredMaternalAge (c k₁) (c k₂) R γ ∧
            Gp = γ * inferredMaternalAge (c k₁) (c k₂) R γ)) ∧
    (GenerationTimeExplanation c pairs observed plausible γ ↔
      ∃ Gp Gm : ℝ, (Gp, Gm) ∈ plausible ∧ Gp = γ * Gm ∧
        (∀ k : K, 0 ≤ paternalMean (c k) Gp ∧ 0 ≤ maternalMean (c k) Gm) ∧
        (∀ i : I, 0 < totalMean (c (pairs i).2) Gp Gm ∧
          LinearConstraint (c (pairs i).1) (c (pairs i).2) (observed i) Gp Gm)) ∧
    (GenerationTimeExplanation c pairs observed plausible γ →
      ∃ t : ℝ, (γ * t, t) ∈ plausible ∧ observed =
        fun i : I => expectedRatio (c (pairs i).1) (c (pairs i).2) (γ * t) t) ∧
    ((∃ i j : I,
      inferenceDenominator (c (pairs i).1) (c (pairs i).2) (observed i) γ ≠ 0 ∧
      inferenceDenominator (c (pairs j).1) (c (pairs j).2) (observed j) γ ≠ 0 ∧
      inferredMaternalAge (c (pairs i).1) (c (pairs i).2) (observed i) γ ≠
        inferredMaternalAge (c (pairs j).1) (c (pairs j).2) (observed j) γ) →
      ¬ GenerationTimeExplanation c pairs observed plausible γ) ∧
    ((∃ i : I,
      inferenceDenominator (c (pairs i).1) (c (pairs i).2) (observed i) γ ≠ 0 ∧
      (γ * inferredMaternalAge (c (pairs i).1) (c (pairs i).2) (observed i) γ,
        inferredMaternalAge (c (pairs i).1) (c (pairs i).2) (observed i) γ) ∉ plausible) →
      ¬ GenerationTimeExplanation c pairs observed plausible γ)

end WantedExt.Biology.GenerationTimeMutationRatiosWanted
