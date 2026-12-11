/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.StructuredObservations
public import MathlibExt.Probability.HellingerDistanceKernel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The decision-estimation coefficient

In decision making with structured observations, a model assigns each decision a law on pairs of a
real reward and an observation. For a class of models, a reference model and a scale `γ > 0`, the
decision-estimation coefficient is the value of a game: the learner picks a distribution over
decisions, an adversary picks a model in the class, and the learner pays the regret of its decision
under that model minus `γ` times the squared Hellinger distance between the laws of that model and
of the reference model at the decision. The coefficient of the class is the largest value over the
reference models that are mixtures of models in the class.

## Main definitions

* `mixtures`: the mixtures of models in a class, its convex hull `co(𝓜)`.
* `decRef`: the decision-estimation coefficient `dec_γ(𝓜, M̄)` relative to a reference model.
* `dec`: the decision-estimation coefficient `dec_γ(𝓜)`, the supremum of `dec_γ(𝓜, M̄)` over
  `M̄ ∈ co(𝓜)`.

## Main results

* `integrable_payoff`: for a model with bounded means, the payoff inside the expectation is
  integrable against every finite measure on the decisions, when the decisions are countable or the
  reward–observation space is countably generated.

## Implementation notes

Models are main's `Model`, probability kernels from a measurable decision space, so the
distributions `p ∈ Δ(Π)` of the source are the probability measures on the decisions, and the
expectation over `π ∼ p` is the Bochner integral against `p`.

The source writes `f^M(π_M)` for the mean reward of an optimal decision `π_M ∈ argmax_π f^M(π)`.
Here it is the real supremum `⨆ π, M.meanReward π` of the mean rewards, as in main's `regret`;
when an optimal decision exists the two agree (`Model.iSup_meanReward_eq`), and the supremum is
defined without one.

The squared Hellinger distance `D²_H(P, Q) = ∫ (√(dP/dν) - √(dQ/dν))² dν` of the source is
`2 * hellingerDist P Q ^ 2`, as main's `hellingerDist` carries the factor `1/2`.

The infimum and suprema are those of real numbers. For a class of models with bounded means
(`Model.HasBoundedMeans`) and `γ ≥ 0`, the payoff lies in `[-2γ, 1]`, so the suprema over models
and the infimum over distributions are bounded. The payoff is measurable, hence integrable, when
the decisions are countable or the reward–observation space is countably generated
(`integrable_payoff`, through `measurable_hellingerDist_kernel`), which covers a real reward with an
observation in a standard Borel space. Without these assumptions the definitions follow Mathlib's
conventions: an unbounded real supremum is `0`, as is the integral of a function that is not
integrable.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2: Section 7.1 (the framework and the bounded-mean
  convention), Section 7.2 (the squared Hellinger distance), Section 7.3, Eqs. (7.10) and (7.11),
  and Section 5.3 (the convex hull as the set of all convex combinations).
* D. J. Foster, N. Golowich and Y. Han, "Tight guarantees for interactive decision making with the
  decision-estimation coefficient", *Proceedings of Thirty Sixth Conference on Learning Theory*,
  PMLR 195 (2023), 3969–4043: Section 1.2, Eqs. (3) and (4), and Appendix B (decisions form a
  measurable space).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance
open scoped NNReal ENNReal

namespace Cslib.MachineLearning.DecisionMaking

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- **Mixtures of models.** In decision making with structured observations, a model $M$ assigns
each decision $\pi$ a probability law $M(\pi)$ on pairs of a real reward and an observation. A
model $\bar M$ is a mixture of models in a class $\mathcal M$ if there are models
$M_1, \dots, M_n \in \mathcal M$ and weights $w_1, \dots, w_n \ge 0$ with
$w_1 + \dots + w_n = 1$ such that $\bar M(\pi) = \sum_{i=1}^n w_i M_i(\pi)$ for every decision
$\pi$. The mixtures of models in $\mathcal M$ form the convex hull $\mathrm{co}(\mathcal M)$.

Source: D. J. Foster and A. Rakhlin, "Foundations of reinforcement learning and interactive
decision making", lecture notes, arXiv:2312.16730v2: Section 7.3, Eq. (7.11), and Section 5.3,
where the convex hull of a class is the set of all convex combinations of its elements. -/
def mixtures (𝓜 : Set (Model D O)) : Set (Model D O) :=
  {M | ∃ (n : ℕ) (w : Fin n → ℝ≥0) (Ms : Fin n → Model D O), (∀ i, Ms i ∈ 𝓜) ∧
    ∑ i, w i = 1 ∧ ∀ π, M.kernel π = ∑ i, (w i : ℝ≥0∞) • (Ms i).kernel π}

/-- **Decision-estimation coefficient relative to a reference model.** In decision making with
structured observations, a model $M$ assigns each decision $\pi$ a probability law $M(\pi)$ on pairs
$(r, o)$ of a real reward $r$ and an observation $o$, and its mean reward $f^M(\pi)$ is the mean of
$r$ under $M(\pi)$. For a scale parameter $\gamma > 0$, a class $\mathcal M$ of models and a
reference model $\bar M$, the decision-estimation coefficient is
$$\mathrm{dec}_\gamma(\mathcal M, \bar M) = \inf_{p} \sup_{M \in \mathcal M}
  \mathbb{E}_{\pi \sim p}\Big[\sup_{\pi'} f^M(\pi') - f^M(\pi)
  - \gamma\, D_H^2\big(M(\pi), \bar M(\pi)\big)\Big],$$
where $p$ ranges over the probability measures on the decisions, $\mathbb{E}_{\pi \sim p}$ is the
integral against $p$, $\sup_{\pi'} f^M(\pi')$ is the largest mean reward of $M$, and
$D_H^2(P, Q) = 2\, d_{\mathrm{Hell}}(P, Q)^2$ is the squared Hellinger distance, with
$d_{\mathrm{Hell}}$ the Hellinger distance. The infimum and suprema are those of real numbers, with
the largest mean reward taken to be $0$ when the mean rewards are unbounded above, and the integral
taken to be $0$ when its integrand is not integrable.

Source: introduced here, for the decision-estimation coefficient of D. J. Foster and
A. Rakhlin, "Foundations of reinforcement learning and interactive decision making", lecture
notes, arXiv:2312.16730v2: Section 7.3, Eq. (7.10), which is stated there with the mean reward
$f^M(\pi_M)$ of an optimal decision $\pi_M$ in place of the largest mean reward. -/
noncomputable def decRef (γ : ℝ) (𝓜 : Set (Model D O)) (M' : Model D O) : ℝ :=
  ⨅ p : ProbabilityMeasure D, ⨆ M : 𝓜,
    ∫ π, ((⨆ π', (M : Model D O).meanReward π') - (M : Model D O).meanReward π -
      γ * (2 * hellingerDist ((M : Model D O).kernel π) (M'.kernel π) ^ 2)) ∂(p : Measure D)

/-- **Decision-estimation coefficient.** In decision making with structured observations, for a
scale parameter $\gamma > 0$ and a class $\mathcal M$ of models, the decision-estimation coefficient
is
$$\mathrm{dec}_\gamma(\mathcal M) = \sup_{\bar M \in \mathrm{co}(\mathcal M)}
  \mathrm{dec}_\gamma(\mathcal M, \bar M),$$
the supremum, over the mixtures $\bar M$ of models in $\mathcal M$, of the decision-estimation
coefficient relative to $\bar M$. The supremum is that of real numbers, taken to be $0$ when the
values are unbounded above.

Here a model $M$ assigns each decision $\pi$ a probability law $M(\pi)$ on pairs of a real reward
and an observation; $\bar M$ is a mixture of models in $\mathcal M$ if
$\bar M(\pi) = \sum_{i=1}^n w_i M_i(\pi)$ for every decision $\pi$, for some models
$M_1, \dots, M_n \in \mathcal M$ and weights $w_i \ge 0$ with $w_1 + \dots + w_n = 1$; and
$\mathrm{dec}_\gamma(\mathcal M, \bar M) = \inf_p \sup_{M \in \mathcal M}
\mathbb{E}_{\pi \sim p}[\sup_{\pi'} f^M(\pi') - f^M(\pi) - \gamma\, D_H^2(M(\pi), \bar M(\pi))]$,
with $p$ ranging over the probability measures on the decisions, $f^M$ the mean reward of $M$ and
$D_H^2 = 2\, d_{\mathrm{Hell}}^2$ the squared Hellinger distance.

Source: D. J. Foster and A. Rakhlin, "Foundations of reinforcement learning and interactive
decision making", lecture notes, arXiv:2312.16730v2: Section 7.3, Eq. (7.11). -/
noncomputable def dec (γ : ℝ) (𝓜 : Set (Model D O)) : ℝ :=
  ⨆ M' : mixtures 𝓜, decRef γ 𝓜 M'

/-- **The payoff of the decision-estimation coefficient is integrable.** Let $M$ be a model whose
reward is integrable under each $M(\pi)$ with mean $f^M(\pi) \in [0, 1]$, let $\bar M$ be a model,
let $\gamma$ be a real number and let $p$ be a finite measure on the decisions, where the decisions
are countable or the $\sigma$-algebra of the reward–observation pairs is countably generated. Then
$\pi \mapsto \sup_{\pi'} f^M(\pi') - f^M(\pi) - \gamma\, D_H^2(M(\pi), \bar M(\pi))$ is integrable
against $p$.

Here a model assigns each decision a probability law on pairs of a real reward and an observation,
$\sup_{\pi'} f^M(\pi')$ is the real supremum of the mean rewards and
$D_H^2 = 2\, d_{\mathrm{Hell}}^2$ is the squared Hellinger distance.

Source: derived here. -/
theorem integrable_payoff [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)]
    {M : Model D O} (hM : M.HasBoundedMeans) (M' : Model D O) (γ : ℝ) (p : Measure D)
    [IsFiniteMeasure p] :
    Integrable (fun π => (⨆ π', M.meanReward π') - M.meanReward π -
      γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2)) p := by
  have hmeas : Measurable fun π => (⨆ π', M.meanReward π') - M.meanReward π -
      γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2) :=
    (measurable_const.sub M.measurable_meanReward).sub (measurable_const.mul
      (measurable_const.mul ((measurable_hellingerDist_kernel M.kernel M'.kernel).pow_const 2)))
  refine Integrable.of_mem_Icc (-(2 * |γ|)) (1 + 2 * |γ|) hmeas.aemeasurable
    (Filter.Eventually.of_forall fun π => ?_)
  have hbdd : BddAbove (Set.range M.meanReward) :=
    ⟨1, Set.forall_mem_range.2 fun π' => (hM π').2.2⟩
  have : Nonempty D := ⟨π⟩
  have h1 : M.meanReward π ≤ ⨆ π', M.meanReward π' := le_ciSup hbdd π
  have h2 : (⨆ π', M.meanReward π') ≤ 1 := ciSup_le fun π' => (hM π').2.2
  have h3 : 0 ≤ M.meanReward π := (hM π).2.1
  have hH0 := hellingerDist_nonneg (M.kernel π) (M'.kernel π)
  have hH1 := hellingerDist_le_one (M.kernel π) (M'.kernel π)
  have hsq : 2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2 ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨by positivity, by nlinarith⟩
  have hg : |γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2)| ≤ 2 * |γ| := by
    rw [abs_mul, abs_of_nonneg hsq.1]
    nlinarith [abs_nonneg γ, hsq.2]
  have hg' := abs_le.mp hg
  constructor <;> linarith [hg'.1, hg'.2]

end Cslib.MachineLearning.DecisionMaking
