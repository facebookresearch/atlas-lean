/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.RandomFitnessGenerations
public import MathlibExt.Probability.StableDistribution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Limit theorems for mutant generations under bounded random fitness increments

Deferred limit theorems of Durrett, Foo, Leder, Mayberry and Michor for the model of
`Domains.Biology.CancerGenomics.RandomFitnessGenerations`: type-`0` cells number
`V₀ e^{λ₀ t}` with `λ₀ = a₀ - d₀ > 0` (birth rate `a₀`, death rate `d₀ ≥ 0`), type-`(k-1)` cells
produce type-`k` mutants at rate `u_k`, and each mutation adds to the birth rate an independent
increment with a measurable density `g` such that `0 ≤ g ≤ G` on `[0, b]`, `g` is continuous at
`b` from the left, and `g(b) > 0` (assumption `(∗)`, with `b > 0`). The size `Z₁(t)` of the first
generation has the law `firstGenerationLaw V₀ a₀ d₀ u₁ b g t`; write `α = λ₀ / (λ₀ + b)` and
`p = b / λ₀`.

* `firstGeneration_laplace_limit` (Theorem 2): the Laplace transform of
  `t^{1+p} e^{-(λ₀ + b) t} Z₁(t)` converges to `exp(-V₀ u₁ θ^α c_1(λ₀, b))`, the rescaled size
  converges in distribution to a law `V₁` with that Laplace transform, `V₁` is stable of index
  `α`, and `P(V₁ > v) ≍ v^{-α}`.
* `firstGeneration_poisson_limit` (Theorem 3): the expected number of first-generation clones
  whose rescaled size exceeds `z` tends to `A_1(λ₀, b) u₁ V₀ z^{-α}`, and `V₁` is the law of the
  sum of the points of a Poisson process on `(0, ∞)` with that mean measure.
* `meanFrom_asymptotics` (Theorem 4): the mean integral of the `k`-th generation satisfies
  `V₀ M_k(t) ∼ V₀ u₁ ⋯ u_k g(b)^k e^{(λ₀ + k b) t} / (t^k b^k k!)`. Its case `k = 1` is
  `Domains.Biology.CancerGenomics.RandomFitnessGenerations.tendsto_meanFrom_one`.

## References

* R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
  progression with random fitness values*, Theoretical Population Biology 78 (2010), 54–66,
  <https://doi.org/10.1016/j.tpb.2010.05.001>; arXiv:1003.1927 (numbering of the preprint):
  Section 1.1 (Theorems 2–4 and Eq. (1.1)), Section 3 (proofs of Theorems 2 and 3) and Section 4
  (proof of Theorem 4).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open MathlibExt.Probability.StableDistribution

namespace WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted

/-- **Stable Laplace limit of the first generation (Theorem 2).** Let `V₀ > 0`, `0 ≤ d₀ < a₀`,
`u₁ > 0` and `b > 0`, and let `g` be measurable with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b`
from the left (`ContinuousWithinAt g (Iic b) b`) and with `g(b) > 0`. Write `λ₀ = a₀ - d₀`,
`α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t = t^{1 + b/λ₀} e^{-(λ₀ + b) t}` and
`c_1 = firstConst (g b) a₀ λ₀ b`, and let `μ_t = firstGenerationLaw V₀ a₀ d₀ u₁ b g t` be the
law of `Z₁(t)`. Then:

* for every `θ ≥ 0`, `∫ e^{-θ S(t) n} dμ_t(n) → exp(-V₀ u₁ θ^α c_1)` as `t → ∞`;
* there is a probability law `V₁` on `[0, ∞)` with `∫ e^{-θ v} dV₁(v) = exp(-V₀ u₁ θ^α c_1)`
  for every `θ ≥ 0`, such that `∫ φ(S(t) n) dμ_t(n) → ∫ φ dV₁` for every bounded continuous
  `φ : ℝ → ℝ` (convergence in distribution of `S(t) Z₁(t)` to `V₁`);
* `V₁` is stable of index `α` (`IsStable`), and there are `C₁, C₂ > 0` with
  `C₁ v^{-α} ≤ P(V₁ > v) ≤ C₂ v^{-α}` for all large `v`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 2 and Eq. (1.1), with the constant of Eq. (3.8) and the
tail remark after Theorem 2; proof in Section 3. -/
public theorem_wanted firstGeneration_laplace_limit {V₀ a₀ d₀ u₁ b G : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hgb : 0 < g b) :
    (∀ θ : ℝ, 0 ≤ θ → Tendsto (fun t : ℝ => ∫ n : ℕ, exp (-(θ * firstScale a₀ d₀ b t * n))
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop
      (𝓝 (exp (-(V₀ * u₁ * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)) *
        firstConst (g b) a₀ (a₀ - d₀) b))))) ∧
    ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ V (Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V =
        exp (-(V₀ * u₁ * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)) * firstConst (g b) a₀ (a₀ - d₀) b))) ∧
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (∫ v, φ v ∂V))) ∧
      IsStable V ((a₀ - d₀) / (a₀ - d₀ + b)) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ v in atTop,
        C₁ * v ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) ≤ V.real (Ioi v) ∧
          V.real (Ioi v) ≤ C₂ * v ^ (-((a₀ - d₀) / (a₀ - d₀ + b)))

/-- **Poisson point-process limit of the first generation (Theorem 3).** Under the hypotheses
of `firstGeneration_laplace_limit` (`V₀ > 0`, `0 ≤ d₀ < a₀`, `u₁ > 0`, `b > 0`, `g` measurable
with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b` from the left, `g(b) > 0`), write
`λ₀ = a₀ - d₀`, `α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t`,
`A = poissonConst (g b) a₀ λ₀ b · u₁ · V₀` and `η_t = firstClusterIntensity V₀ a₀ d₀ u₁ b g t`
for the intensity of the first-generation clone sizes. Then:

* for every `z > 0`, the expected number `η_t {n | z < S(t) n}` of clones contributing more
  than `z` to `S(t) Z₁(t)` tends to `A z^{-α}`;
* every probability law `V₁` on `ℝ` to which `S(t) Z₁(t)` converges in distribution (tested
  against bounded continuous functions) has, for every `θ ≥ 0`, the Laplace transform
  `∫ e^{-θ v} dV₁(v) = exp(-∫ (1 - e^{-θ z}) dμ(z))` of the sum of the points of a Poisson
  process with mean measure `μ = poissonMeanMeasure A α`, for which `μ(z, ∞) = A z^{-α}`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 3; proof and the constant `A_1(λ₀, b)` in Section 3. -/
public theorem_wanted firstGeneration_poisson_limit {V₀ a₀ d₀ u₁ b G : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hgb : 0 < g b) :
    (∀ z : ℝ, 0 < z → Tendsto (fun t : ℝ =>
        firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n : ℕ | z < firstScale a₀ d₀ b t * n}) atTop
      (𝓝 (ENNReal.ofReal (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        z ^ (-((a₀ - d₀) / (a₀ - d₀ + b))))))) ∧
    ∀ V : Measure ℝ, IsProbabilityMeasure V →
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (∫ v, φ v ∂V))) →
      ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-∫ z, (1 - exp (-(θ * z)))
        ∂(poissonMeanMeasure (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀)
          ((a₀ - d₀) / (a₀ - d₀ + b))))

/-- **Asymptotics of the `k`-th generation mean integral (Theorem 4).** Let `k ≥ 1`, `V₀ > 0`,
`λ₀ > 0`, `b > 0`, `u_j > 0` for `1 ≤ j ≤ k`, and let `g` be measurable with `0 ≤ g ≤ G` on
`[0, b]`, continuous at `b` from the left and with `g(b) > 0`. Then the mean integral `V₀ M_k(t)`,
`M_k = meanFrom b g u k λ₀`, satisfies
`V₀ M_k(t) ∼ V₀ u₁ ⋯ u_k g(b)^k e^{(λ₀ + k b) t} / (t^k b^k k!)` as `t → ∞`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 4; proof from Eq. (4.1) in Section 4. -/
public theorem_wanted meanFrom_asymptotics {V₀ l₀ b G : ℝ} {g : ℝ → ℝ} {u : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hV₀ : 0 < V₀) (hl₀ : 0 < l₀) (hb : 0 < b)
    (hu : ∀ j ∈ Finset.Icc 1 k, 0 < u j) (hgm : Measurable g)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (hgc : ContinuousWithinAt g (Iic b) b)
    (hgb : 0 < g b) :
    Tendsto (fun t : ℝ => V₀ * meanFrom b g u k l₀ t /
      (V₀ * (∏ j ∈ Finset.Icc 1 k, u j) * g b ^ k / (t ^ k * b ^ k * k.factorial) *
        exp ((l₀ + k * b) * t))) atTop (𝓝 1)

end WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted
