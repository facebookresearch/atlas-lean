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
real reward and an observation. For a class of models, a reference model and a real scale `γ`, the
decision-estimation coefficient is the value of a game: the learner picks a distribution over
decisions, an adversary picks a model in the class, and the learner pays the regret of its decision
under that model minus `γ` times the squared Hellinger distance between the laws of that model and
of the reference model at the decision. The coefficient of the class is the supremum of these
values over the reference models that are mixtures of models in the class. The source takes
`γ > 0` and models whose mean rewards lie in `[0, 1]`.

## Main definitions

* `dec`: the decision-estimation coefficient `dec_γ(𝓜)`, the supremum of `dec_γ(𝓜, M̄)` over the
  mixtures `M̄` of models in `𝓜`.

The helpers `mixtures`, the mixtures of models in a class (its convex hull `co(𝓜)`), `decRef`, the
coefficient `dec_γ(𝓜, M̄)` relative to a reference model, and `integrable_payoff`, the
integrability of the payoff, have `--` comments. The docstring of `dec` states the mixtures and
`dec_γ(𝓜, M̄)`.

## Implementation notes

Models are probability kernels from a measurable decision space (`Model`), so the distributions
`p ∈ Δ(Π)` of the source are the probability measures on the decisions, and the expectation over
`π ∼ p` is the Bochner integral against `p`.

The source writes `f^M(π_M)` for the mean reward of an optimal decision `π_M ∈ argmax_π f^M(π)`.
Here it is the real supremum `⨆ π, M.meanReward π` of the mean rewards, as in `regret`. When an
optimal decision exists the two agree (`Model.iSup_meanReward_eq`), and the supremum is defined
without one.

The squared Hellinger distance `D²_H(P, Q) = ∫ (√(dP/dν) - √(dQ/dν))² dν` of the source is
`2 * hellingerDist P Q ^ 2`, as `hellingerDist` carries the factor `1/2`.

The infimum and suprema are those of real numbers. For a class of models with bounded means
(`Model.HasBoundedMeans`) and `γ ≥ 0`, the payoff lies in `[-2γ, 1]`, so the suprema over models
and the infimum over distributions are bounded. The payoff is measurable, hence integrable, when
the decisions are countable or the reward–observation space is countably generated
(`integrable_payoff`, through `measurable_hellingerDist_kernel`), which covers a real reward with an
observation in a standard Borel space. Without these assumptions the definitions follow Mathlib's
conventions: a real supremum of a set unbounded above, a real infimum of a set unbounded below, and
a supremum or infimum over an empty index are `0`, and so is the integral of a function that is not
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

-- Helper, stated in `dec`'s docstring: the mixtures of models in a class `𝓜`, the models `M̄`
-- with `M̄(π) = ∑ wᵢ Mᵢ(π)` for every decision `π`, for some models `M₁, …, Mₙ ∈ 𝓜` and weights
-- `wᵢ ≥ 0` with `∑ wᵢ = 1`. They form the convex hull `co(𝓜)` of Foster and Rakhlin, Section 7.3,
-- Eq. (7.11), and Section 5.3.
@[nolint docBlame]
def mixtures (𝓜 : Set (Model D O)) : Set (Model D O) :=
  {M | ∃ (n : ℕ) (w : Fin n → ℝ≥0) (Ms : Fin n → Model D O), (∀ i, Ms i ∈ 𝓜) ∧
    ∑ i, w i = 1 ∧ ∀ π, M.kernel π = ∑ i, (w i : ℝ≥0∞) • (Ms i).kernel π}

-- Helper, stated in `dec`'s docstring: the decision-estimation coefficient `dec_γ(𝓜, M̄)` of a
-- class `𝓜` relative to a reference model `M̄` at a real scale `γ`, the infimum over the
-- probability measures `p` on the decisions of the supremum over `M ∈ 𝓜` of the integral against
-- `p` of `π ↦ ⨆ π', f^M(π') - f^M(π) - γ D²_H(M(π), M̄(π))`, with `D²_H = 2 d²_Hell`. Real infima
-- and suprema are `0` for values unbounded below or above and over an empty index set. Foster and
-- Rakhlin, Section 7.3, Eq. (7.10), state it for `γ > 0` and models with mean rewards in `[0, 1]`,
-- with the mean reward `f^M(π_M)` of an optimal decision `π_M` in place of `⨆ π', f^M(π')`.
@[nolint docBlame]
noncomputable def decRef (γ : ℝ) (𝓜 : Set (Model D O)) (M' : Model D O) : ℝ :=
  ⨅ p : ProbabilityMeasure D, ⨆ M : 𝓜,
    ∫ π, ((⨆ π', (M : Model D O).meanReward π') - (M : Model D O).meanReward π -
      γ * (2 * hellingerDist ((M : Model D O).kernel π) (M'.kernel π) ^ 2)) ∂(p : Measure D)

/-- **Decision-estimation coefficient.** In decision making with structured observations, for a
real scale parameter $\gamma$ and a class $\mathcal M$ of models, the decision-estimation
coefficient is
$$\mathrm{dec}_\gamma(\mathcal M) = \sup_{\bar M \in \mathrm{co}(\mathcal M)}
  \mathrm{dec}_\gamma(\mathcal M, \bar M),$$
the supremum, over the mixtures $\bar M$ of models in $\mathcal M$, of the decision-estimation
coefficient relative to $\bar M$. The supremum is that of real numbers: it is $0$ when the values
are unbounded above, and when there are no mixtures, as for the empty class.

Here a model $M$ assigns each decision $\pi$ a probability law $M(\pi)$ on pairs of a real reward
and an observation; $\bar M$ is a mixture of models in $\mathcal M$ if
$\bar M(\pi) = \sum_{i=1}^n w_i M_i(\pi)$ for every decision $\pi$, for some models
$M_1, \dots, M_n \in \mathcal M$ and weights $w_i \ge 0$ with $w_1 + \dots + w_n = 1$; and
$\mathrm{dec}_\gamma(\mathcal M, \bar M) = \inf_p \sup_{M \in \mathcal M}
\mathbb{E}_{\pi \sim p}[\sup_{\pi'} f^M(\pi') - f^M(\pi) - \gamma\, D_H^2(M(\pi), \bar M(\pi))]$,
with $p$ ranging over the probability measures on the decisions, $f^M$ the mean reward of $M$,
$\sup_{\pi'} f^M(\pi')$ the supremum of the mean rewards of $M$, $\mathbb{E}_{\pi \sim p}$ the
integral against $p$, and $D_H^2 = 2\, d_{\mathrm{Hell}}^2$ the squared Hellinger distance. There,
a real supremum of values unbounded above, a real infimum of values unbounded below, a supremum
or infimum over an empty index set, and the integral of a function that is not integrable are $0$.
In particular $\mathrm{dec}_\gamma(\mathcal M, \bar M)$ is $0$ for the empty class and when there
are no decisions.

Source: introduced here, for the decision-estimation coefficients of D. J. Foster and
A. Rakhlin, "Foundations of reinforcement learning and interactive decision making", lecture
notes, arXiv:2312.16730v2: Section 7.3, Eqs. (7.10) and (7.11), which are stated there for
$\gamma > 0$ and models whose mean rewards lie in $[0, 1]$, with the mean reward $f^M(\pi_M)$ of an
optimal decision $\pi_M$ in place of the supremum of the mean rewards. -/
noncomputable def dec (γ : ℝ) (𝓜 : Set (Model D O)) : ℝ :=
  ⨆ M' : mixtures 𝓜, decRef γ 𝓜 M'

-- Helper: for a model `M` with bounded means, a model `M'`, a real `γ` and a finite measure `p`
-- on the decisions, the payoff `π ↦ ⨆ π', f^M(π') - f^M(π) - γ D²_H(M(π), M'(π))` is integrable
-- against `p`, when the decisions are countable or the reward–observation space is countably
-- generated.
@[nolint docBlame]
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
