/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Kernel.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Convex.StdSimplex
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Linear combinations of base models

An episodic Markov decision process `(S, A, P, R, H, P₁)` has transition laws `P(· | s, a)`,
probability measures on the states `S`, reward laws `R(· | s, a)`, probability measures on
`[0, 1]`, a horizon `H` and an initial distribution `P₁`. `IsNormalizedEpisodicMDP H P₁ P R` asks
in addition that under every policy the total reward `r₁ + ⋯ + r_H` lies in `[0, 1]` almost surely.

Base models `M₁, …, M_K` share `S`, `A`, `H` and `P₁` and differ in their laws `(P^k, R^k)`. Given
a feature map `φ : S × A → Δ_{d-1}` into the probability simplex of `ℝ^d`
(`Convexity.StdSimplex ℝ (Fin d)`) and a parameter `W` in `combinationParams K d`, the set `𝒲₀` of
real `K × d` matrices with nonnegative entries whose columns sum to `1` (so with entries in
`[0, 1]`), the linearly combined model `M(W)` mixes the base laws with the weights `Wφ(s, a)`:
`combinedLaw ν φ W (s, a) = ∑ k, max ([Wφ(s, a)]_k) 0 • ν^k(· | s, a)`, a measure for every real
`W`, for the transition laws (`ν = P`) and for the reward laws (`ν = R`). The approximation error
of the class for a true model `M* = (P*, R*)` is `combinationError`, the infimum over `W ∈ 𝒲₀` of
`sup_{(s, a)} (‖P*(· | s, a) - P^W(· | s, a)‖ + ‖R*(· | s, a) - R^W(· | s, a)‖)` for the total
variation norm `‖·‖`, Mathlib's `tvDist`.

## Main results

* `exists_weights_eq_mulVec`: for `W ∈ 𝒲₀` and `v ∈ Δ_{d-1}`, `W *ᵥ v ∈ Δ_{K-1}`, the convex
  combination of the columns of `W` with the weights `v`; so the weights `Wφ(s, a)` lie in
  `Δ_{K-1}`.
* `isProbabilityMeasure_combinedLaw`: for `W ∈ 𝒲₀` and base laws that are probability measures,
  every law of `M(W)` is a probability measure; `exists_isMarkovKernel_combinedLaw`: for
  `W ∈ 𝒲₀`, if the base laws are Markov kernels and the features are measurable, the laws of `M(W)`
  form a Markov kernel.
* `exists_not_isNormalizedEpisodicMDP_combinedLaw`: the bound on the total reward is not inherited.
  Two base models on four states, one action and horizon `3`, with deterministic transitions and
  shared deterministic rewards, each with its total reward in `[0, 1]`, have an equal-weight
  combination, with `d = 1` and `φ ≡ 1`, whose laws are probability measures but whose total reward
  exceeds `1` with positive probability (it is `2` with probability `1 / 4`).
* `exists_isMinOn_combinationObjective`: for `K ≥ 1` base models and true and base laws that are
  probability measures, the infimum `combinationError` is attained at some `W* ∈ 𝒲₀`. The objective
  is continuous on the compact set `𝒲₀`: it moves by at most `4 ∑_{k, j} |W_{kj} - W'_{kj}|`
  between `W, W' ∈ 𝒲₀`.
* `combinationError_eq_zero_iff`: under the same hypotheses, the error is `0` if and only if
  `M* = M(W)` for some `W ∈ 𝒲₀`, and if and only if `M* = M(W*)` for any minimizer `W*`.
* `image_combinedLaw_single`: with `d = 1` and `φ ≡ 1` the models `M(W)`, `W ∈ 𝒲₀`, are the
  global convex combinations `∑ k, w_k • M_k` with `w ∈ Δ_{K-1}`.
* `partition_feature`: the indicator vector of a partition `{X_i}` of `S × A` lies in `Δ_{d-1}`;
  for the feature map it gives, the weights `Wφ(s, a)` on the cell `X_i` are the `i`-th column of
  `W`, so they are constant on each cell, and every choice of one weight vector in `Δ_{K-1}` for
  each cell arises from some `W ∈ 𝒲₀`.

The total variation norm `tvDist` is twice the distance `sup_B |μ(B) - ν(B)|` of probability
measures, `MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist`, and
for discrete laws it is the `ℓ¹` distance of the masses,
`MathlibExt.Probability.TotalVariationDistance.tvDist_toMeasure_eq_tsum_abs_sub`.

## Implementation notes

* `combinationParams K d` is `{W | IsRowStochastic fun j i => W i j}`: the transpose of `W` is
  row-stochastic in the sense of the repository's rectangular `IsRowStochastic`, with nonnegative
  entries and rows summing to `1`. `mem_combinationParams_iff` gives the source's form, entries in
  `[0, 1]` and columns summing to `1`.
* The laws are measures given pointwise, `P : S × A → Measure S` and
  `R : S × A → Measure unitInterval`, with no measurability in `(s, a)`;
  `exists_isMarkovKernel_combinedLaw` treats measurable base kernels.
* `combinedLaw` takes any real matrix `W` and counts a negative weight as `0` (`ENNReal.ofReal`);
  the results assume `W ∈ 𝒲₀`, where no weight is negative. The approximation error is defined as
  an infimum, which `exists_isMinOn_combinationObjective` shows to be attained, as the source's
  minimum asserts.
* A policy is a sequence `π : ℕ → S → A` of maps, stage `h ∈ {1, …, H}` taking the action
  `π h s_h`, as the source's `π : S × [H] → A`. The bound on the total reward is read stage by stage
  (`totalRewardMemIcc`), an iterated almost-everywhere statement that needs no measurability of the
  laws or the policy. For measurable laws and policies, iterating `Measure.ae_compProd_iff` turns it
  into the statement that the total reward lies in `[0, 1]` almost surely under the law of the
  trajectory; that identification is not used here.
* The repository's `CountableEpisodicMDP` has stage-dependent probability mass functions on
  countably many states and deterministic rewards; the source's models have stationary laws on
  arbitrary state spaces and random rewards, so their laws are measures here.

## References

A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using
Linearly Combined Model Ensembles*, International Conference on Artificial Intelligence and
Statistics (AISTATS 2020), PMLR 108:2010–2020; arXiv:1910.10597v1, Section 2 (setting and
notation), Definition 2.1, Examples 2.2 and 2.3, and Eqs. (1)–(2).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Convexity Matrix Filter Topology
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

section Setting

variable {S A : Type*} [MeasurableSpace S]

-- `totalRewardMemIcc P R π n h s g`: started at stage `h` in state `s`, with the reward `g`
-- collected so far, the `n` stages `h, …, h + n - 1`, played with the actions `π h' s_{h'}`,
-- bring the total reward into `[0, 1]` almost surely. At each of them the reward
-- `r ∼ R(· | s, π h s)` and the next state `s' ∼ P(· | s, π h s)` are drawn independently, and
-- almost surely is read stage by stage.
noncomputable def totalRewardMemIcc (P : S × A → Measure S) (R : S × A → Measure unitInterval)
    (π : ℕ → S → A) : ℕ → ℕ → S → ℝ → Prop
  | 0, _, _, g => g ∈ Set.Icc (0 : ℝ) 1
  | n + 1, h, s, g => ∀ᵐ r : unitInterval ∂R (s, π h s), ∀ᵐ s' ∂P (s, π h s),
      totalRewardMemIcc P R π n (h + 1) s' (g + r)

/-- **Episodic MDP with total reward in the unit interval.** Let $\mathcal{S}$ be a measurable
space of states, $\mathcal{A}$ a set of actions and $H \in \mathbb{N}$. An episodic Markov decision
process $(\mathcal{S}, \mathcal{A}, P, R, H, P_1)$ with total reward in $[0, 1]$ consists of an
initial distribution $P_1$, a probability measure on $\mathcal{S}$, and, for every pair
$(s, a) \in \mathcal{S} \times \mathcal{A}$, a transition law $P(\cdot \mid s, a)$, a probability
measure on $\mathcal{S}$, and a reward law $R(\cdot \mid s, a)$, a probability measure on $[0, 1]$,
such that under every policy the total reward $r_1 + \dots + r_H$ lies in $[0, 1]$ almost surely.
A policy is a sequence of maps $\pi_h : \mathcal{S} \to \mathcal{A}$; under it $s_1 \sim P_1$ and,
for $h = 1, \dots, H$, the action is $a_h = \pi_h(s_h)$, and the reward
$r_h \sim R(\cdot \mid s_h, a_h)$ and the next state $s_{h+1} \sim P(\cdot \mid s_h, a_h)$ are drawn
independently. Almost surely is read stage by stage: for almost every $s_1$, almost every $r_1$ and
almost every $s_2$, and so on up to almost every $r_H$ and $s_{H+1}$, the sum
$r_1 + \dots + r_H$ lies in $[0, 1]$. No measurability in $(s, a)$ is asked of the laws.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Section 2, which assumes the bound on the total reward in all MDPs of interest and under all
policies $\pi : \mathcal{S} \times [H] \to \mathcal{A}$. -/
structure IsNormalizedEpisodicMDP (H : ℕ) (P₁ : Measure S) (P : S × A → Measure S)
    (R : S × A → Measure unitInterval) : Prop where
  /-- The initial distribution is a probability measure. -/
  isProbabilityMeasure_init : IsProbabilityMeasure P₁
  /-- Every transition law is a probability measure. -/
  isProbabilityMeasure_trans (x : S × A) : IsProbabilityMeasure (P x)
  /-- Every reward law is a probability measure. -/
  isProbabilityMeasure_reward (x : S × A) : IsProbabilityMeasure (R x)
  /-- Under every policy the total reward lies in `[0, 1]` almost surely. -/
  totalReward_mem_Icc (π : ℕ → S → A) : ∀ᵐ s ∂P₁, totalRewardMemIcc P R π H 1 s 0

end Setting

section Combination

variable {S A Ω : Type*} [MeasurableSpace Ω] {K d : ℕ}

/-- **Parameter set of a linear combination of base models.** For $K, d \in \mathbb{N}$, the
parameter set of the linear combinations of $K$ base models with $d$ features is the set
$\mathcal{W}_0$ of real $K \times d$ matrices with nonnegative entries whose columns sum to $1$,

$$
\mathcal{W}_0 = \Big\{ W \in \mathbb{R}^{K \times d} : W_{ij} \ge 0 \text{ for all } i \in [K]
\text{ and } j \in [d], \text{ and } \sum_{i=1}^{K} W_{ij} = 1 \text{ for all } j \in [d] \Big\},
$$

that is, the matrices whose transpose is row-stochastic: nonnegative entries, each row summing to
$1$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Definition 2.1, which writes the set as
$\{W \in [0,1]^{K \times d} : \sum_{i=1}^{K} W_{ij} = 1 \text{ for all } j \in [d]\}$. -/
def combinationParams (K d : ℕ) : Set (Matrix (Fin K) (Fin d) ℝ) :=
  {W | IsRowStochastic fun j i => W i j}

-- Membership in `𝒲₀` in the source's form: entries in `[0, 1]` and columns summing to `1`. A
-- nonnegative entry is at most the sum of its column.
theorem mem_combinationParams_iff {W : Matrix (Fin K) (Fin d) ℝ} :
    W ∈ combinationParams K d ↔ (∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ j, ∑ i, W i j = 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun i j => ⟨h0 j i, ?_⟩, h1⟩
    exact (Finset.single_le_sum (f := fun k => W k j) (fun k _ => h0 j k)
      (Finset.mem_univ i)).trans_eq (h1 j)
  · rintro ⟨h01, h1⟩
    exact ⟨fun j i => (h01 i j).1, h1⟩

/-- **Linear combination of base models with feature-dependent weights.** Let $\mathcal{S}$ and
$\mathcal{A}$ be sets, $\Omega$ a measurable space and $K, d \in \mathbb{N}$. Let
$\nu^1, \dots, \nu^K$ assign to each pair $(s, a) \in \mathcal{S} \times \mathcal{A}$ a measure
$\nu^k(\cdot \mid s, a)$ on $\Omega$, let $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$
be a feature map into the probability simplex of $\mathbb{R}^d$ and let $W$ be a real
$K \times d$ matrix. The linear combination of the $\nu^k$ with parameter $W$ is, for each pair
$(s, a)$, the measure

$$
\nu^W(\cdot \mid s, a) = \sum_{k=1}^{K} \max\big([W\phi(s, a)]_k, 0\big) \,
\nu^k(\cdot \mid s, a)
$$

on $\Omega$, where $W\phi(s, a) \in \mathbb{R}^K$ is the product of $W$ and the vector
$\phi(s, a)$: a negative weight counts as $0$. Applied to the transition laws $P^k$ on
$\mathcal{S}$ and the reward laws $R^k$ on $[0, 1]$ of base models $M_1, \dots, M_K$, it gives,
for $W$ in the set $\mathcal{W}_0$ of real $K \times d$ matrices with entries in $[0, 1]$ whose
columns sum to $1$, the measures $P^W$ and $R^W$ that define the model $M(W)$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Section 2 and Definition 2.1. The source writes $M(W)$ "for any parameter $W \in \mathcal{W}$ with
$\mathcal{W}_0 \equiv \{\dots\}$" (p. 2), never defining $\mathcal{W}$, and takes base models whose
transition and reward laws are probability distributions. The statement above forms $M(W)$ for
$W \in \mathcal{W}_0$; here $W$ is any real matrix, a negative weight counting as $0$, and the
$\nu^k$ are any measures.

Source claims: Modi, Jiang, Tewari and Singh write: "An MDP $M$ is specified by a tuple
$(\mathcal{S}, \mathcal{A}, P, R, H, P_1)$, where $\mathcal{S}$ is the state space and $\mathcal{A}$
is the action space. $P$ denotes the transition kernel describing the system dynamics
$P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$ and $R$ is the per-timestep reward
function $R : \mathcal{S} \times \mathcal{A} \to \Delta([0, 1])$." (Section 2, p. 2) and "We assume
that the total reward $\sum_{h=1}^H r_h$ lies in $[0, 1]$ almost surely in all MDPs of interest and
under all policies." (Section 2, p. 3). Their Definition 2.1 (p. 2) reads: "For given model ensemble
$\{M_1, \ldots, M_K\}$ and the feature map $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$,
we consider models parametrized by $W$ with the following transition and reward functions:"
$P^W(\cdot \mid s, a) = \sum_{k=1}^K [W\phi(s, a)]_k P^k(\cdot \mid s, a)$ and
$R^W(\cdot \mid s, a) = \sum_{k=1}^K [W\phi(s, a)]_k R^k(\cdot \mid s, a)$, and continues: "We
will use $M(W)$ to denote such a model for any parameter $W \in \mathcal{W}$ with
$\mathcal{W}_0 \equiv \{W \in [0, 1]^{K \times d} :
\sum_{i=1}^K W_{ij} = 1 \text{ for all } j \in [d]\}$." (p. 2). -/
noncomputable def combinedLaw (ν : Fin K → S × A → Measure Ω) (φ : S × A → StdSimplex ℝ (Fin d))
    (W : Matrix (Fin K) (Fin d) ℝ) (x : S × A) : Measure Ω :=
  ∑ k, ENNReal.ofReal ((W *ᵥ ⇑(φ x).weights) k) • ν k x

-- The columns of `W ∈ 𝒲₀`, as points of the simplex `Δ_{K-1}`.
private noncomputable def column {W : Matrix (Fin K) (Fin d) ℝ} (hW : W ∈ combinationParams K d)
    (j : Fin d) : StdSimplex ℝ (Fin K) :=
  StdSimplex.ofWeights (fun i => W i j) (fun i => ((mem_combinationParams_iff.mp hW).1 i j).1)
    ((mem_combinationParams_iff.mp hW).2 j)

/-- **Weights of a linear combination of base models lie in the simplex.** Let
$K, d \in \mathbb{N}$, let $W \in [0,1]^{K \times d}$ have columns summing to $1$, and let
$v \in \Delta_{d-1}$ be a probability vector of $\mathbb{R}^d$. Then the product
$Wv \in \mathbb{R}^K$ is a probability vector, $Wv \in \Delta_{K-1}$: it is the convex combination
$\sum_j v_j W_{\cdot j}$ of the columns of $W$. In particular, for a feature map $\phi$ with values
in $\Delta_{d-1}$, the weights $W\phi(s, a)$ of the linear combination $M(W)$ lie in $\Delta_{K-1}$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Definition 2.1, where the weights are used as such and the inclusion is not stated. -/
theorem exists_weights_eq_mulVec {W : Matrix (Fin K) (Fin d) ℝ} (hW : W ∈ combinationParams K d)
    (v : StdSimplex ℝ (Fin d)) : ∃ w : StdSimplex ℝ (Fin K), ⇑w.weights = W *ᵥ ⇑v.weights := by
  refine ⟨iConvexComb v (column hW), funext fun k => ?_⟩
  rw [StdSimplex.weights_iConvexComb_apply]
  simp [column, Matrix.mulVec, dotProduct, mul_comm]

-- A convex combination `∑ k, w k • μ k` of probability measures, with weights `w ∈ Δ_{K-1}`, is a
-- probability measure.
private theorem isProbabilityMeasure_sum_smul (w : StdSimplex ℝ (Fin K)) {μ : Fin K → Measure Ω}
    (hμ : ∀ k, IsProbabilityMeasure (μ k)) :
    IsProbabilityMeasure (∑ k, ENNReal.ofReal (w.weights k) • μ k) := by
  constructor
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => w.weights_nonneg k, w.total_of_fintype,
    ENNReal.ofReal_one]

-- For `W ∈ 𝒲₀`, the law `ν^W(· | x)` is the combination with the weights of a point of `Δ_{K-1}`.
private theorem exists_combinedLaw_eq {W : Matrix (Fin K) (Fin d) ℝ}
    (hW : W ∈ combinationParams K d) (ν : Fin K → S × A → Measure Ω)
    (φ : S × A → StdSimplex ℝ (Fin d)) (x : S × A) :
    ∃ w : StdSimplex ℝ (Fin K), ⇑w.weights = W *ᵥ ⇑(φ x).weights ∧
      combinedLaw ν φ W x = ∑ k, ENNReal.ofReal (w.weights k) • ν k x := by
  obtain ⟨w, hw⟩ := exists_weights_eq_mulVec hW (φ x)
  exact ⟨w, hw, by simp only [combinedLaw, ← hw]⟩

/-- **Laws of a linear combination of base models are probability measures.** Let $\mathcal{S}$ and
$\mathcal{A}$ be sets, $\Omega$ a measurable space and $K, d \in \mathbb{N}$, let
$\nu^1, \dots, \nu^K$ assign to each pair $(s, a) \in \mathcal{S} \times \mathcal{A}$ probability
measures $\nu^k(\cdot \mid s, a)$ on $\Omega$, let $\phi : \mathcal{S} \times \mathcal{A} \to
\Delta_{d-1}$ be a feature map into the probability simplex and let $W \in [0,1]^{K \times d}$
have columns summing to $1$. Then for every pair $(s, a)$ the law
$\nu^W(\cdot \mid s, a) = \sum_{k} [W\phi(s, a)]_k \, \nu^k(\cdot \mid s, a)$ is a probability
measure. Applied to transition laws on $\mathcal{S}$ and to reward laws on $[0, 1]$, this makes the
laws of $M(W)$ transition and reward laws again.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Definition 2.1, where the laws of $M(W)$ are used as such and this is not stated. -/
theorem isProbabilityMeasure_combinedLaw {ν : Fin K → S × A → Measure Ω}
    (hν : ∀ k x, IsProbabilityMeasure (ν k x)) (φ : S × A → StdSimplex ℝ (Fin d))
    {W : Matrix (Fin K) (Fin d) ℝ} (hW : W ∈ combinationParams K d) (x : S × A) :
    IsProbabilityMeasure (combinedLaw ν φ W x) := by
  obtain ⟨w, -, hx⟩ := exists_combinedLaw_eq hW ν φ x
  rw [hx]
  exact isProbabilityMeasure_sum_smul w fun k => hν k x

/-- **Laws of a linear combination of base kernels form a Markov kernel.** Let $\mathcal{S}$,
$\mathcal{A}$ and $\Omega$ be measurable spaces and $K, d \in \mathbb{N}$, let
$\nu^1, \dots, \nu^K$ be Markov kernels from $\mathcal{S} \times \mathcal{A}$ to $\Omega$, let
$\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ be a feature map into the probability
simplex whose coordinates $\phi_j$ are measurable and let $W \in [0,1]^{K \times d}$ have columns
summing to $1$. Then $(s, a) \mapsto \sum_{k} [W\phi(s, a)]_k \, \nu^k(\cdot \mid s, a)$ is a
Markov kernel from $\mathcal{S} \times \mathcal{A}$ to $\Omega$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Section 2, which calls the transition law a transition kernel with no measurability stated, and
Definition 2.1; the source does not state this. -/
theorem exists_isMarkovKernel_combinedLaw [MeasurableSpace S] [MeasurableSpace A]
    {ν : Fin K → Kernel (S × A) Ω} [∀ k, IsMarkovKernel (ν k)] {φ : S × A → StdSimplex ℝ (Fin d)}
    (hφ : ∀ j, Measurable fun x => (φ x).weights j) {W : Matrix (Fin K) (Fin d) ℝ}
    (hW : W ∈ combinationParams K d) :
    ∃ κ : Kernel (S × A) Ω, IsMarkovKernel κ ∧
      ∀ x, κ x = combinedLaw (fun k => ⇑(ν k)) φ W x := by
  have hmeas : Measurable (combinedLaw (fun k => ⇑(ν k)) φ W) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [combinedLaw, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ (Kernel.measurable_coe _ hB)
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hφ j)
  refine ⟨⟨_, hmeas⟩, ⟨fun x => ?_⟩, fun x => rfl⟩
  exact isProbabilityMeasure_combinedLaw (fun k x => inferInstance) φ hW x

-- The real mass `∑ k, w k * μ k (B)` of a set under a combination with nonnegative weights.
private theorem toReal_sum_smul_apply {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    {μ : Fin K → Measure Ω} (hμ : ∀ k, IsFiniteMeasure (μ k)) (B : Set Ω) :
    ((∑ k, ENNReal.ofReal (w k) • μ k) B).toReal = ∑ k, w k * (μ k B).toReal := by
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _)]

-- Two combinations of the same probability measures, with weights `w, w' ∈ Δ_{K-1}`, are at total
-- variation norm at most `2 ∑ k, |w k - w' k|`: by `tvDist = 2 * totalVariationDist`, a bound on
-- `|μ_w(B) - μ_{w'}(B)| = |∑ k, (w k - w' k) μ k (B)|` for every measurable `B` suffices.
private theorem tvDist_sum_smul_le (w w' : StdSimplex ℝ (Fin K)) {μ : Fin K → Measure Ω}
    (hμ : ∀ k, IsProbabilityMeasure (μ k)) :
    tvDist (∑ k, ENNReal.ofReal (w.weights k) • μ k) (∑ k, ENNReal.ofReal (w'.weights k) • μ k) ≤
      2 * ∑ k, |w.weights k - w'.weights k| := by
  have := isProbabilityMeasure_sum_smul w hμ
  have := isProbabilityMeasure_sum_smul w' hμ
  rw [MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist]
  refine mul_le_mul_of_nonneg_left (ciSup_le fun B => ?_) zero_le_two
  rw [toReal_sum_smul_apply (fun k => w.weights_nonneg k) (fun k => inferInstance),
    toReal_sum_smul_apply (fun k => w'.weights_nonneg k) (fun k => inferInstance),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right (abs_nonneg _) (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one))

end Combination

section Example

-- The example: four states, one action, the rewards `0, 1, 1, 0` of the states, shared by both
-- models, and the next states `1, 3, 3, 3` (first model) and `3, 2, 3, 3` (second model). Under
-- the first model the states are `0, 1, 3` and the total reward is `1`; under the second they are
-- `0, 3, 3` and it is `0`. The equal-weight combination goes `0, 1, 2` with probability `1 / 4`,
-- collecting `0 + 1 + 1 = 2`.
private def exampleReward : Fin 4 → unitInterval := ![0, 1, 1, 0]

private def exampleNext : Fin 2 → Fin 4 → Fin 4 := ![![1, 3, 3, 3], ![3, 2, 3, 3]]

private theorem half_mulVec_single :
    (Matrix.of fun _ _ => 1 / 2 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ
        ⇑(StdSimplex.single (0 : Fin 1) : StdSimplex ℝ (Fin 1)).weights = fun _ => 1 / 2 := by
  funext k
  simp [Matrix.mulVec, dotProduct]

/-- **Linear combinations of base models need not keep the total reward in the unit interval.**
There are two base models on the four states $\mathcal{S} = \{0, 1, 2, 3\}$, one action and
horizon $H = 3$, with the initial distribution $P_1 = \delta_0$, deterministic transitions
$P^k(\cdot \mid s, a) = \delta_{n_k(s)}$ and deterministic rewards
$R^k(\cdot \mid s, a) = \delta_{r(s)}$ shared by the two models, each an episodic MDP whose total
reward lies in $[0, 1]$ almost surely under every policy, such that for $d = 1$, the feature map
$\phi \equiv 1$ and the parameter $W = (1/2, 1/2)^{\mathsf{T}} \in \mathcal{W}_0$ the transition and
reward laws of the linearly combined model $M(W)$ are probability measures but $M(W)$ is not such
an MDP: its total reward does not lie in $[0, 1]$ almost surely. So the bound on the total reward
of the base models does not carry over to the models $M(W)$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Section 2, which assumes the bound in all MDPs of interest; the source does not state the
example. -/
theorem exists_not_isNormalizedEpisodicMDP_combinedLaw :
    ∃ (n : Fin 2 → Fin 4 → Fin 4) (r : Fin 4 → unitInterval),
      let P : Fin 2 → Fin 4 × Unit → Measure (Fin 4) := fun k x => Measure.dirac (n k x.1)
      let R : Fin 2 → Fin 4 × Unit → Measure unitInterval := fun _ x => Measure.dirac (r x.1)
      let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1 / 2
      (∀ k, IsNormalizedEpisodicMDP 3 (Measure.dirac 0) (P k) (R k)) ∧
        W ∈ combinationParams 2 1 ∧
        (∀ x, IsProbabilityMeasure (combinedLaw P (fun _ => StdSimplex.single 0) W x) ∧
          IsProbabilityMeasure (combinedLaw R (fun _ => StdSimplex.single 0) W x)) ∧
        ¬ IsNormalizedEpisodicMDP 3 (Measure.dirac 0)
          (combinedLaw P (fun _ => StdSimplex.single 0) W)
          (combinedLaw R (fun _ => StdSimplex.single 0) W) := by
  refine ⟨exampleNext, exampleReward, ?_⟩
  intro P R W
  have hW : W ∈ combinationParams 2 1 := mem_combinationParams_iff.mpr
    ⟨fun i j => ⟨by simp [W], by simp [W]; norm_num⟩, fun j => by simp [W]⟩
  have hPW : ∀ x, combinedLaw P (fun _ => StdSimplex.single 0) W x =
      ENNReal.ofReal (1 / 2) • Measure.dirac (exampleNext 0 x.1) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (exampleNext 1 x.1) := fun x => by
    simp only [combinedLaw, W, half_mulVec_single, P, Fin.sum_univ_two]
  have hRW : ∀ x, combinedLaw R (fun _ => StdSimplex.single 0) W x =
      ENNReal.ofReal (1 / 2) • Measure.dirac (exampleReward x.1) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (exampleReward x.1) := fun x => by
    simp only [combinedLaw, W, half_mulVec_single, R, Fin.sum_univ_two]
  refine ⟨fun k => ⟨inferInstance, fun x => by simp only [P]; infer_instance,
      fun x => by simp only [R]; infer_instance, fun π => ?_⟩, hW,
    fun x => ⟨isProbabilityMeasure_combinedLaw (fun k x => by simp only [P]; infer_instance) _ hW x,
      isProbabilityMeasure_combinedLaw (fun k x => by simp only [R]; infer_instance) _ hW x⟩, ?_⟩
  · fin_cases k <;>
      simp [totalRewardMemIcc, P, R, exampleNext, exampleReward, ae_dirac_eq]
  · intro h
    have h3 := h.totalReward_mem_Icc fun _ _ => ()
    have hhalf : ENNReal.ofReal (1 / 2) ≠ 0 := by norm_num
    simp only [totalRewardMemIcc, hPW, hRW, ae_add_measure_iff,
      Measure.ae_ennreal_smul_measure_iff hhalf, ae_dirac_eq, Filter.eventually_pure] at h3
    simp [exampleNext, exampleReward] at h3
    norm_num at h3

end Example

section ApproximationError

variable {S A : Type*} [MeasurableSpace S] {K d : ℕ}

-- The objective `sup_{(s, a)} (‖P*(· | s, a) - P^W(· | s, a)‖ + ‖R*(· | s, a) - R^W(· | s, a)‖)`
-- at a parameter `W`, for the total variation norm `tvDist`. As every `⨆` in `ℝ`, it is `0` when
-- `S × A` is empty or the family is not bounded above.
noncomputable def combinationObjective (Pstar : S × A → Measure S)
    (Rstar : S × A → Measure unitInterval) (P : Fin K → S × A → Measure S)
    (R : Fin K → S × A → Measure unitInterval) (φ : S × A → StdSimplex ℝ (Fin d))
    (W : Matrix (Fin K) (Fin d) ℝ) : ℝ :=
  ⨆ x, (tvDist (Pstar x) (combinedLaw P φ W x) + tvDist (Rstar x) (combinedLaw R φ W x))

/-- **Approximation error of a linear combination of base models.** Let $\mathcal{S}$ be a
measurable space, $\mathcal{A}$ a set and $K, d \in \mathbb{N}$. For a true model $M^\ast$ with
transition laws $P^\ast(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws $R^\ast(\cdot \mid s, a)$
on $[0, 1]$, base models with laws $P^k$ and $R^k$, $k \in [K]$, and a feature map
$\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$, the approximation error of the linear
combinations $M(W)$ is

$$
\theta = \inf_{W \in \mathcal{W}_0} \sup_{(s, a) \in \mathcal{S} \times \mathcal{A}} \Big(
\lVert P^\ast(\cdot \mid s, a) - P^W(\cdot \mid s, a) \rVert_{TV} +
\lVert R^\ast(\cdot \mid s, a) - R^W(\cdot \mid s, a) \rVert_{TV} \Big),
$$

where $\mathcal{W}_0$ is the set of real $K \times d$ matrices with entries in $[0, 1]$ whose
columns sum to $1$, $P^W$ and $R^W$ are the laws of $M(W)$, and $\lVert \nu_1 - \nu_2 \rVert_{TV}$
is the total variation norm of the difference of two finite measures (Mathlib's `tvDist`, $0$ if
one of them is not finite). The supremum and the infimum are taken in $\mathbb{R}$: the supremum is
$0$ when $\mathcal{S} \times \mathcal{A}$ is empty or the family is not bounded above, and the
infimum is $0$ when $\mathcal{W}_0$ is empty.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Eqs. (1)–(2), which write the norms as $\lVert \cdot \rVert_1$ and the infimum as a minimum over the
parameter set $\mathcal{W}$. -/
noncomputable def combinationError (Pstar : S × A → Measure S)
    (Rstar : S × A → Measure unitInterval) (P : Fin K → S × A → Measure S)
    (R : Fin K → S × A → Measure unitInterval) (φ : S × A → StdSimplex ℝ (Fin d)) : ℝ :=
  sInf (combinationObjective Pstar Rstar P R φ '' combinationParams K d)

-- `𝒲₀` is compact: it is closed in the product `[0, 1]^{K × d}`.
theorem isCompact_combinationParams : IsCompact (combinationParams K d) := by
  have hset : combinationParams K d =
      {W : Matrix (Fin K) (Fin d) ℝ | ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1} ∩
        {W | ∀ j, ∑ i, W i j = 1} :=
    Set.ext fun W => mem_combinationParams_iff
  have hbox : {W : Matrix (Fin K) (Fin d) ℝ | ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 :=
    Set.ext fun W => ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ i) j (Set.mem_univ j)⟩
  have hcompact :
      IsCompact {W : Matrix (Fin K) (Fin d) ℝ | ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1} := by
    rw [hbox]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {W : Matrix (Fin K) (Fin d) ℝ | ∀ j, ∑ i, W i j = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i j)
        continuous_const
  rw [hset]
  exact hcompact.inter_right hclosed

-- `𝒲₀` is nonempty for `K ≥ 1`: the matrix whose first row is `1` lies in it.
theorem combinationParams_nonempty [NeZero K] : (combinationParams K d).Nonempty :=
  ⟨Matrix.of fun i _ => if i = 0 then 1 else 0, mem_combinationParams_iff.mpr
    ⟨fun i j => by by_cases hi : i = 0 <;> simp [hi], fun j => by simp⟩⟩

-- The weights `Wv` and `W'v` of `v ∈ Δ_{d-1}` differ by at most `∑_{k, j} |W_{kj} - W'_{kj}|`.
private theorem sum_abs_mulVec_sub_le (W W' : Matrix (Fin K) (Fin d) ℝ)
    (v : StdSimplex ℝ (Fin d)) :
    ∑ k, |(W *ᵥ ⇑v.weights) k - (W' *ᵥ ⇑v.weights) k| ≤ ∑ k, ∑ j, |W k j - W' k j| := by
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (v.weights_nonneg j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (v.weights_apply_le_one j)

variable {Pstar : S × A → Measure S} {Rstar : S × A → Measure unitInterval}
  {P : Fin K → S × A → Measure S} {R : Fin K → S × A → Measure unitInterval}
  {φ : S × A → StdSimplex ℝ (Fin d)}

-- For base laws that are probability measures, at a pair `x` and parameters `W, W' ∈ 𝒲₀`, the
-- two total variation norms of the objective move by at most `4 ∑_{k, j} |W_{kj} - W'_{kj}|`.
private theorem objective_term_le (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) {W W' : Matrix (Fin K) (Fin d) ℝ}
    (hW : W ∈ combinationParams K d) (hW' : W' ∈ combinationParams K d) (x : S × A) :
    tvDist (Pstar x) (combinedLaw P φ W x) + tvDist (Rstar x) (combinedLaw R φ W x) ≤
      tvDist (Pstar x) (combinedLaw P φ W' x) + tvDist (Rstar x) (combinedLaw R φ W' x) +
        4 * ∑ k, ∑ j, |W k j - W' k j| := by
  obtain ⟨w, hw⟩ := exists_weights_eq_mulVec hW (φ x)
  obtain ⟨w', hw'⟩ := exists_weights_eq_mulVec hW' (φ x)
  have hPW : combinedLaw P φ W x = ∑ k, ENNReal.ofReal (w.weights k) • P k x := by
    simp only [combinedLaw, ← hw]
  have hPW' : combinedLaw P φ W' x = ∑ k, ENNReal.ofReal (w'.weights k) • P k x := by
    simp only [combinedLaw, ← hw']
  have hRW : combinedLaw R φ W x = ∑ k, ENNReal.ofReal (w.weights k) • R k x := by
    simp only [combinedLaw, ← hw]
  have hRW' : combinedLaw R φ W' x = ∑ k, ENNReal.ofReal (w'.weights k) • R k x := by
    simp only [combinedLaw, ← hw']
  have hD : 2 * ∑ k, |w'.weights k - w.weights k| ≤ 2 * ∑ k, ∑ j, |W k j - W' k j| := by
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have := sum_abs_mulVec_sub_le W W' (φ x)
    simp only [← hw, ← hw'] at this
    simpa only [abs_sub_comm (w'.weights _)] using this
  have := isProbabilityMeasure_sum_smul w' fun k => hP k x
  have := isProbabilityMeasure_sum_smul w' fun k => hR k x
  have h1 : tvDist (Pstar x) (combinedLaw P φ W x) ≤
      tvDist (Pstar x) (combinedLaw P φ W' x) + 2 * ∑ k, ∑ j, |W k j - W' k j| := by
    rw [hPW, hPW']
    exact (tvDist_triangle _ (∑ k, ENNReal.ofReal (w'.weights k) • P k x) _).trans
      (add_le_add le_rfl ((tvDist_sum_smul_le w' w fun k => hP k x).trans hD))
  have h2 : tvDist (Rstar x) (combinedLaw R φ W x) ≤
      tvDist (Rstar x) (combinedLaw R φ W' x) + 2 * ∑ k, ∑ j, |W k j - W' k j| := by
    rw [hRW, hRW']
    exact (tvDist_triangle _ (∑ k, ENNReal.ofReal (w'.weights k) • R k x) _).trans
      (add_le_add le_rfl ((tvDist_sum_smul_le w' w fun k => hR k x).trans hD))
  linarith

-- For true and base laws that are probability measures, each term of the objective at `W ∈ 𝒲₀`
-- is at most `4`.
private theorem objective_term_le_four (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x)) (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) {W : Matrix (Fin K) (Fin d) ℝ}
    (hW : W ∈ combinationParams K d) (x : S × A) :
    tvDist (Pstar x) (combinedLaw P φ W x) + tvDist (Rstar x) (combinedLaw R φ W x) ≤ 4 := by
  have := isProbabilityMeasure_combinedLaw hP φ hW x
  have := isProbabilityMeasure_combinedLaw hR φ hW x
  have hP2 : tvDist (Pstar x) (combinedLaw P φ W x) ≤ 2 := tvDist_le_add.trans (by simp; norm_num)
  have hR2 : tvDist (Rstar x) (combinedLaw R φ W x) ≤ 2 := tvDist_le_add.trans (by simp; norm_num)
  linarith

-- The objective is nonnegative.
private theorem combinationObjective_nonneg (W : Matrix (Fin K) (Fin d) ℝ) :
    0 ≤ combinationObjective Pstar Rstar P R φ W :=
  Real.iSup_nonneg fun _ => add_nonneg tvDist_nonneg tvDist_nonneg

-- For true and base laws that are probability measures and `W ∈ 𝒲₀`, each term of the objective
-- is at most the objective.
private theorem le_combinationObjective (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x)) (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) {W : Matrix (Fin K) (Fin d) ℝ}
    (hW : W ∈ combinationParams K d) (x : S × A) :
    tvDist (Pstar x) (combinedLaw P φ W x) + tvDist (Rstar x) (combinedLaw R φ W x) ≤
      combinationObjective Pstar Rstar P R φ W := by
  refine le_ciSup (f := fun y => tvDist (Pstar y) (combinedLaw P φ W y) +
    tvDist (Rstar y) (combinedLaw R φ W y)) ⟨4, ?_⟩ x
  rintro _ ⟨y, rfl⟩
  exact objective_term_le_four hPstar hRstar hP hR hW y

-- For true and base laws that are probability measures, the objective moves by at most
-- `4 ∑_{k, j} |W_{kj} - W'_{kj}|` between `W, W' ∈ 𝒲₀`.
private theorem combinationObjective_le_add (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x)) (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) {W W' : Matrix (Fin K) (Fin d) ℝ}
    (hW : W ∈ combinationParams K d) (hW' : W' ∈ combinationParams K d) :
    combinationObjective Pstar Rstar P R φ W ≤
      combinationObjective Pstar Rstar P R φ W' + 4 * ∑ k, ∑ j, |W k j - W' k j| := by
  have hD : 0 ≤ 4 * ∑ k, ∑ j, |W k j - W' k j| := by positivity
  refine Real.iSup_le (fun x => ?_) (add_nonneg (combinationObjective_nonneg W') hD)
  refine (objective_term_le (Pstar := Pstar) (Rstar := Rstar) hP hR hW hW' x).trans ?_
  exact add_le_add (le_combinationObjective hPstar hRstar hP hR hW' x) le_rfl

-- For true and base laws that are probability measures, the objective is continuous on `𝒲₀`.
private theorem continuousOn_combinationObjective (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x)) (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) :
    ContinuousOn (combinationObjective Pstar Rstar P R φ) (combinationParams K d) := by
  intro W' hW'
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous fun W : Matrix (Fin K) (Fin d) ℝ => 4 * ∑ k, ∑ j, |W k j - W' k j| :=
    continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
      ((continuous_id.matrix_elem k j).sub continuous_const).abs)
  have hlim : Tendsto (fun W : Matrix (Fin K) (Fin d) ℝ => 4 * ∑ k, ∑ j, |W k j - W' k j|)
      (𝓝[combinationParams K d] W') (𝓝 0) := by
    have := hcont.tendsto W'
    simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with W hW
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · linarith [combinationObjective_le_add (φ := φ) hPstar hRstar hP hR hW hW']
  · have := combinationObjective_le_add (φ := φ) hPstar hRstar hP hR hW' hW
    simp only [abs_sub_comm (W' _ _)] at this
    linarith

-- A minimizer of the objective over `𝒲₀` attains the infimum `combinationError`.
private theorem combinationError_eq_of_isMinOn {Wstar : Matrix (Fin K) (Fin d) ℝ}
    (hWstar : Wstar ∈ combinationParams K d)
    (hmin : IsMinOn (combinationObjective Pstar Rstar P R φ) (combinationParams K d) Wstar) :
    combinationError Pstar Rstar P R φ = combinationObjective Pstar Rstar P R φ Wstar :=
  IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hWstar, by
    rintro _ ⟨W, hW, rfl⟩
    exact isMinOn_iff.mp hmin W hW⟩

/-- **Approximation error of a linear combination of base models is attained.** Let
$\mathcal{S}$ be a measurable space, $\mathcal{A}$ a set and $K, d \in \mathbb{N}$ with $K \ge 1$.
Let $M^\ast$ have transition laws $P^\ast(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws
$R^\ast(\cdot \mid s, a)$ on $[0, 1]$, let the base models $M_1, \dots, M_K$ have transition laws
$P^k(\cdot \mid s, a)$ and reward laws $R^k(\cdot \mid s, a)$, all of them probability measures,
and let $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ be a feature map into the
probability simplex. Then the infimum $\theta$ over $W \in \mathcal{W}_0$ of the objective
$\sup_{(s, a)} \big( \lVert P^\ast(\cdot \mid s, a) - P^W(\cdot \mid s, a) \rVert_{TV} +
\lVert R^\ast(\cdot \mid s, a) - R^W(\cdot \mid s, a) \rVert_{TV} \big)$, with $\mathcal{W}_0$ the
real $K \times d$ matrices with entries in $[0, 1]$ whose columns sum to $1$ and
$\lVert \cdot \rVert_{TV}$ the total variation norm, is a minimum: some $W^\ast \in \mathcal{W}_0$
minimizes the objective over $\mathcal{W}_0$, and its value there is $\theta$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Eqs. (1)–(2) and the sentence after them, which define $\theta$ as a minimum and $W^\ast$ as a
parameter attaining it, without a proof that the minimum exists. -/
theorem exists_isMinOn_combinationObjective [NeZero K]
    (hPstar : ∀ x, IsProbabilityMeasure (Pstar x)) (hRstar : ∀ x, IsProbabilityMeasure (Rstar x))
    (hP : ∀ k x, IsProbabilityMeasure (P k x)) (hR : ∀ k x, IsProbabilityMeasure (R k x)) :
    ∃ Wstar ∈ combinationParams K d,
      IsMinOn (combinationObjective Pstar Rstar P R φ) (combinationParams K d) Wstar ∧
        combinationObjective Pstar Rstar P R φ Wstar = combinationError Pstar Rstar P R φ := by
  obtain ⟨Wstar, hWstar, hmin⟩ := isCompact_combinationParams.exists_isMinOn
    combinationParams_nonempty (continuousOn_combinationObjective hPstar hRstar hP hR)
  exact ⟨Wstar, hWstar, hmin, (combinationError_eq_of_isMinOn hWstar hmin).symm⟩

-- For true and base laws that are probability measures, the objective vanishes at `W ∈ 𝒲₀`
-- exactly when `M* = M(W)`.
private theorem combinationObjective_eq_zero_iff (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x)) (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) {W : Matrix (Fin K) (Fin d) ℝ}
    (hW : W ∈ combinationParams K d) :
    combinationObjective Pstar Rstar P R φ W = 0 ↔
      ∀ x, Pstar x = combinedLaw P φ W x ∧ Rstar x = combinedLaw R φ W x := by
  constructor
  · intro h0 x
    have := isProbabilityMeasure_combinedLaw hP φ hW x
    have := isProbabilityMeasure_combinedLaw hR φ hW x
    have hx := le_combinationObjective (φ := φ) hPstar hRstar hP hR hW x
    rw [h0] at hx
    have hp : tvDist (Pstar x) (combinedLaw P φ W x) = 0 :=
      le_antisymm (by linarith [tvDist_nonneg (μ := Rstar x) (ν := combinedLaw R φ W x)])
        tvDist_nonneg
    have hr : tvDist (Rstar x) (combinedLaw R φ W x) = 0 :=
      le_antisymm (by linarith [tvDist_nonneg (μ := Pstar x) (ν := combinedLaw P φ W x)])
        tvDist_nonneg
    exact ⟨tvDist_eq_zero_iff.mp hp, tvDist_eq_zero_iff.mp hr⟩
  · intro h
    simp only [combinationObjective, ← fun x => (h x).1, ← fun x => (h x).2, tvDist_self,
      add_zero, Real.iSup_const_zero]

/-- **Zero approximation error of a linear combination of base models is realizability.** Let
$\mathcal{S}$ be a measurable space, $\mathcal{A}$ a set and $K, d \in \mathbb{N}$ with $K \ge 1$.
Let $M^\ast$ have transition laws $P^\ast(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws
$R^\ast(\cdot \mid s, a)$ on $[0, 1]$, let the base models $M_1, \dots, M_K$ have transition laws
$P^k(\cdot \mid s, a)$ and reward laws $R^k(\cdot \mid s, a)$, all of them probability measures,
and let $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ be a feature map into the
probability simplex. Let $\theta$ be the approximation error, the infimum over $W \in \mathcal{W}_0$
of $\sup_{(s, a)} \big( \lVert P^\ast(\cdot \mid s, a) - P^W(\cdot \mid s, a) \rVert_{TV} +
\lVert R^\ast(\cdot \mid s, a) - R^W(\cdot \mid s, a) \rVert_{TV} \big)$. Then $\theta = 0$ if and
only if the true model is realizable, $M^\ast = M(W)$ for some $W \in \mathcal{W}_0$, that is
$P^\ast(\cdot \mid s, a) = P^W(\cdot \mid s, a)$ and
$R^\ast(\cdot \mid s, a) = R^W(\cdot \mid s, a)$ for all $(s, a)$. Moreover, for every
$W^\ast \in \mathcal{W}_0$ that attains $\theta$, $\theta = 0$ if and only if
$M^\ast = M(W^\ast)$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
the sentences after Eqs. (1)–(2): the case $\theta = 0$ is the realizable setting
$M^\ast = M(W^\ast)$ for some $W^\ast$. -/
theorem combinationError_eq_zero_iff [NeZero K]
    (hPstar : ∀ x, IsProbabilityMeasure (Pstar x)) (hRstar : ∀ x, IsProbabilityMeasure (Rstar x))
    (hP : ∀ k x, IsProbabilityMeasure (P k x)) (hR : ∀ k x, IsProbabilityMeasure (R k x)) :
    (combinationError Pstar Rstar P R φ = 0 ↔ ∃ W ∈ combinationParams K d,
        ∀ x, Pstar x = combinedLaw P φ W x ∧ Rstar x = combinedLaw R φ W x) ∧
      ∀ Wstar ∈ combinationParams K d,
        IsMinOn (combinationObjective Pstar Rstar P R φ) (combinationParams K d) Wstar →
        (combinationError Pstar Rstar P R φ = 0 ↔
          ∀ x, Pstar x = combinedLaw P φ Wstar x ∧ Rstar x = combinedLaw R φ Wstar x) := by
  have hstar : ∀ Wstar ∈ combinationParams K d,
      IsMinOn (combinationObjective Pstar Rstar P R φ) (combinationParams K d) Wstar →
        (combinationError Pstar Rstar P R φ = 0 ↔
          ∀ x, Pstar x = combinedLaw P φ Wstar x ∧ Rstar x = combinedLaw R φ Wstar x) :=
    fun Wstar hWstar hmin => by
      rw [combinationError_eq_of_isMinOn hWstar hmin]
      exact combinationObjective_eq_zero_iff hPstar hRstar hP hR hWstar
  refine ⟨⟨fun h0 => ?_, fun ⟨W, hW, hM⟩ => ?_⟩, hstar⟩
  · obtain ⟨Wstar, hWstar, hmin, -⟩ :=
      exists_isMinOn_combinationObjective (φ := φ) hPstar hRstar hP hR
    exact ⟨Wstar, hWstar, (hstar Wstar hWstar hmin).mp h0⟩
  · obtain ⟨Wstar, hWstar, hmin, hval⟩ :=
      exists_isMinOn_combinationObjective (φ := φ) hPstar hRstar hP hR
    have hW0 := (combinationObjective_eq_zero_iff hPstar hRstar hP hR hW).mpr hM
    rw [← hval]
    exact le_antisymm (hW0 ▸ isMinOn_iff.mp hmin W hW) (combinationObjective_nonneg Wstar)

end ApproximationError

section SpecialCases

variable {S A : Type*} {K d : ℕ}

/-- **Global convex combinations as linear combinations of base models.** Let $\mathcal{S}$ be a
measurable space, $\mathcal{A}$ a set and $K \in \mathbb{N}$, and let the base models
$M_1, \dots, M_K$ have transition laws $P^k(\cdot \mid s, a)$ on $\mathcal{S}$ and reward laws
$R^k(\cdot \mid s, a)$ on $[0, 1]$. For $d = 1$ and the constant feature map $\phi \equiv 1$, the
only point of $\Delta_0$, the models $M(W)$, $W \in \mathcal{W}_0$, are exactly the global convex
combinations of the base models: their laws $(P^W, R^W)$ range over the pairs
$\big( \sum_k w_k P^k, \sum_k w_k R^k \big)$ with constant weights $w \in \Delta_{K-1}$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Example 2.2 and the paragraph before it, where $W$ becomes a $K \times 1$ stochastic vector. -/
theorem image_combinedLaw_single [MeasurableSpace S] (P : Fin K → S × A → Measure S)
    (R : Fin K → S × A → Measure unitInterval) :
    (fun W => (combinedLaw P (fun _ => StdSimplex.single 0) W,
        combinedLaw R (fun _ => StdSimplex.single 0) W)) '' combinationParams K 1 =
      Set.range fun w : StdSimplex ℝ (Fin K) =>
        ((fun x => ∑ k, ENNReal.ofReal (w.weights k) • P k x),
          fun x => ∑ k, ENNReal.ofReal (w.weights k) • R k x) := by
  have hmulVec : ∀ W : Matrix (Fin K) (Fin 1) ℝ,
      W *ᵥ ⇑(StdSimplex.single (0 : Fin 1) : StdSimplex ℝ (Fin 1)).weights = fun k => W k 0 := by
    intro W
    funext k
    simp [Matrix.mulVec, dotProduct]
  ext M
  constructor
  · rintro ⟨W, hW, rfl⟩
    have hW' := mem_combinationParams_iff.mp hW
    refine ⟨StdSimplex.ofWeights (fun k => W k 0) (fun k => (hW'.1 k 0).1) (hW'.2 0), ?_⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      simp only [combinedLaw, hmulVec, StdSimplex.ofWeights_weights]
  · rintro ⟨w, rfl⟩
    refine ⟨Matrix.of fun k _ => w.weights k, mem_combinationParams_iff.mpr
      ⟨fun k j => ⟨w.weights_nonneg k, w.weights_apply_le_one k⟩, fun j => by simp⟩, ?_⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      simp only [combinedLaw, hmulVec, Matrix.of_apply]

/-- **Partition features of a linear combination of base models.** Let $\mathcal{S}$ and
$\mathcal{A}$ be sets, $K, d \in \mathbb{N}$, and let $\{X_i\}_{i \in [d]}$ be a partition of
$\mathcal{S} \times \mathcal{A}$: pairwise disjoint sets whose union is
$\mathcal{S} \times \mathcal{A}$ (some of them may be empty). Then:

1. for every pair $(s, a)$ the indicator vector $\big( \mathbb{1}[(s, a) \in X_i] \big)_{i \in [d]}$
lies in the probability simplex $\Delta_{d-1}$;
2. for the feature map $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ with
$\phi_i(s, a) = \mathbb{1}[(s, a) \in X_i]$, every real $K \times d$ matrix $W$ and every
$(s, a) \in X_i$, the weights $W\phi(s, a)$ are the $i$-th column of $W$, so the weights of the
linear combination $M(W)$ are constant on each cell;
3. every choice of a weight vector $c_i \in \Delta_{K-1}$ for each cell $X_i$ arises: there is
$W \in \mathcal{W}_0$ with $W\phi(s, a) = c_i$ for all $(s, a) \in X_i$ and all $i$.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning
using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1,
Example 2.3, for parts 1 and 3 (with this feature map the combination is a special case of
Definition 2.1), and the paragraph before it, which states that the combination weights are
constant within each group (part 2). -/
theorem partition_feature (X : Fin d → Set (S × A))
    (hdisj : Pairwise (Function.onFun Disjoint X)) (hcover : ⋃ i, X i = Set.univ) :
    (∀ x, ∃ v : StdSimplex ℝ (Fin d), ∀ i, v.weights i = (X i).indicator 1 x) ∧
      ∀ φ : S × A → StdSimplex ℝ (Fin d), (∀ x i, (φ x).weights i = (X i).indicator 1 x) →
        (∀ (W : Matrix (Fin K) (Fin d) ℝ) i x, x ∈ X i → W *ᵥ ⇑(φ x).weights = fun k => W k i) ∧
          ∀ c : Fin d → StdSimplex ℝ (Fin K), ∃ W ∈ combinationParams K d,
            ∀ i x, x ∈ X i → W *ᵥ ⇑(φ x).weights = ⇑(c i).weights := by
  -- At a point `x` of the cell `X i`, the indicator vector is the vertex `i`.
  have hind : ∀ i x, x ∈ X i → ∀ j, (X j).indicator (1 : S × A → ℝ) x = if j = i then 1 else 0 := by
    intro i x hx j
    by_cases hj : j = i
    · subst hj
      simp [hx]
    · have hx' : x ∉ X j := fun hxj => Set.disjoint_left.mp (hdisj hj) hxj hx
      simp [hj, hx']
  have hmem : ∀ x, ∃ i, x ∈ X i := fun x => Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)
  have hweights : ∀ φ : S × A → StdSimplex ℝ (Fin d),
      (∀ x i, (φ x).weights i = (X i).indicator 1 x) →
        ∀ (W : Matrix (Fin K) (Fin d) ℝ) i x, x ∈ X i → W *ᵥ ⇑(φ x).weights = fun k => W k i := by
    intro φ hφ W i x hx
    funext k
    simp only [Matrix.mulVec, dotProduct, hφ, hind i x hx, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨fun x => ?_, fun φ hφ => ⟨hweights φ hφ, fun c => ?_⟩⟩
  · obtain ⟨i, hi⟩ := hmem x
    refine ⟨StdSimplex.single i, fun j => ?_⟩
    rw [hind i x hi j, StdSimplex.weights_single, Finsupp.single_apply]
    simp only [eq_comm]
  · refine ⟨Matrix.of fun k i => (c i).weights k, mem_combinationParams_iff.mpr
      ⟨fun k i => ⟨(c i).weights_nonneg k, (c i).weights_apply_le_one k⟩,
        fun i => by simp⟩, fun i x hx => ?_⟩
    rw [hweights φ hφ _ i x hx]
    funext k
    simp

end SpecialCases

end Cslib.Algorithms.Lean.MarkovDecision
