/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure
public import CSLibExt.Algorithms.Lean.MDP.SinglePolicyConcentrability
public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# The Bellman-consistent distribution-shift coefficient

Let `M : MDP S A ℝ` be a Markov decision process with finitely many states and actions, `γ` a
discount and `π : StochasticPolicy S A` a stochastic policy, with Bellman operator
`T^π f = r + γ P^π f` on functions `f : S × A → ℝ` (`stochQBellman`), so that
`(T^π f)(s, a) = r(s, a) + γ ∑ s', P(s' | s, a) f(s', π)` with `f(s', π) = π.expect f s'`. For a
distribution `ν : PMF (S × A)` write `‖g‖²_{2,ν} = 𝔼_ν[g²]` (`PMF.expectENN`). For a class
`F : Set (S × A → ℝ)` and distributions `ν` and `μ`, the Bellman-consistent distribution-shift
coefficient of Xie, Cheng, Jiang, Mineiro and Agarwal (2021, Definition 1) is

  `𝒞(ν; μ, F, π) = ⨆ f ∈ F, ‖f - T^π f‖²_{2,ν} / ‖f - T^π f‖²_{2,μ}`,

an extended nonnegative real (`bellmanConsistentDistributionShift`).

## Main definitions

* `bellmanConsistentDistributionShift M γ ν μ F π`: the coefficient `𝒞(ν; μ, F, π)`.

## Main results

* `bellmanConsistentDistributionShift_le_iSup_div`: `𝒞(ν; μ, F, π) ≤ ‖ν/μ‖_∞ = ⨆ p, ν p / μ p`
  for every `π` and `F`.
* `abs_expect_sub_stochValue_le`: a finite `𝒞(d_π; μ, F, π)`, with `d_π` the normalized
  discounted state-action occupancy of `π` from `s₀`, bounds the error of every `f ∈ F` as an
  estimate of `V^π(s₀)`: `|f(s₀, π) - V^π(s₀)| ≤ √(𝒞(d_π; μ, F, π) ‖f - T^π f‖²_{2,μ}) / (1 - γ)`.
* `bellmanConsistentDistributionShift_occupancyPMF_le_singlePolicyConcentrability`: for a
  deterministic policy, `𝒞(d_π; μ, F, π)` is at most the single-policy concentrability
  coefficient `singlePolicyConcentrability`.
* `bellmanConsistentDistributionShift_singleton_stochQValue`: the coefficient can be far below
  the density ratio: the class `{Q^π}`, whose function takes values in `[0, R_max / (1 - γ)]`
  when the rewards lie in `[0, R_max]`, has coefficient `0` for all distributions, while the
  density ratio is `∞` as soon as `ν` charges a pair that `μ` does not.
* `bellmanConsistentDistributionShift_le_of_linear`: in a linear MDP, for a class of linear
  functions of the features, a lower bound `κ > 0` on the eigenvalues of the feature covariance
  `Σ_μ = ∑ p, μ(p) φ(p) φ(p)ᵀ` bounds the coefficient by `B / κ` for every distribution `ν`, where
  `B` bounds `‖φ‖²`.

The module also proves that `Q^π` is the unique fixed point of `T^π`
(`stochQBellman_eq_self_iff`), the telescoping identity
`f(s₀, π) - V^π(s₀) = (1 - γ)⁻¹ 𝔼_{d_π}[f - T^π f]` (`expect_sub_stochValue_eq`) and that the
supremum over a finite nonempty class is attained
(`exists_mem_bellmanConsistentDistributionShift_eq`).

## Implementation notes

* The coefficient is defined for any real rewards, transition values and discount, and for any
  class of real functions; the results state the hypotheses they use.
* Extended nonnegative real division gives the conventions for a vanishing denominator:
  `0 / 0 = 0` and `u / 0 = ∞` for `u > 0`. The supremum over an empty class is `0`.
* The occupancy `d_π` is the existing normalized discounted state-action occupancy `occupancy`
  of `CSLibExt.Algorithms.Lean.MDP.StochasticPolicy`, from the initial mass of `s₀`, read as a
  probability mass function (`occupancyPMF`).

## References

* T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for
  Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34
  (NeurIPS 2021), arXiv:2106.06926v6: Section 2 (Definition 1 and the remarks after it),
  Section 3.1 (Definition 2) and Appendix B.1.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open Finset Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Bellman-consistent distribution-shift coefficient of a policy and a value class.**
Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
$r(s, a)$ and real transition values $P(s' \mid s, a)$, let $\gamma$ be a real number and let
$\pi$ be a stochastic policy. Its Bellman operator sends $f : S \times A \to \mathbb{R}$ to
$(\mathcal{T}^\pi f)(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, f(s', \pi)$, where
$f(s', \pi) = \sum_{a'} \pi(a' \mid s')\, f(s', a')$ (`stochQBellman`). For a distribution $\nu$
on $S \times A$ write
$\lVert g \rVert_{2,\nu}^2 = \mathbb{E}_{\nu}[g^2] = \sum_{(s, a)} \nu(s, a)\, g(s, a)^2$. For
distributions $\nu$ and $\mu$ on $S \times A$ and a class $\mathcal{F}$ of functions
$S \times A \to \mathbb{R}$, the coefficient is

$$
\mathscr{C}(\nu; \mu, \mathcal{F}, \pi) = \sup_{f \in \mathcal{F}}
  \frac{\lVert f - \mathcal{T}^\pi f \rVert_{2,\nu}^2}
    {\lVert f - \mathcal{T}^\pi f \rVert_{2,\mu}^2},
$$

an element of $[0, \infty]$ computed in the extended nonnegative reals: a ratio $u / 0$ is $0$
when $u = 0$ and $\infty$ when $u > 0$, and the supremum over the empty class is $0$.

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34
(NeurIPS 2021), arXiv:2106.06926v6, Section 2, Definition 1, which writes the maximum of this
ratio over a finite class $\mathcal{F}$ of functions into $[0, V_{\max}]$, for transition
probabilities and $0 \le \gamma < 1$, and gives no convention for a vanishing denominator. -/
noncomputable def bellmanConsistentDistributionShift (M : MDP S A ℝ) (γ : ℝ) (ν μ : PMF (S × A))
    (F : Set (S × A → ℝ)) (π : StochasticPolicy S A) : ℝ≥0∞ :=
  ⨆ f ∈ F, (ν.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)) /
    μ.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)

/-! ## The density-ratio bound -/

-- A weighted sum of values in `[0, ∞]` under `ν`, divided by the same sum under `μ`, is at most
-- `⨆ p, ν p / μ p`.
private theorem expectENN_div_expectENN_le_iSup_div {α : Type*} (ν μ : PMF α)
    (x : α → ℝ≥0∞) : ν.expectENN x / μ.expectENN x ≤ ⨆ p, ν p / μ p := by
  set K := ⨆ p, ν p / μ p with hK
  by_cases htop : K = ⊤
  · rw [htop]
    exact le_top
  have hdom : ∀ p, ν p ≤ K * μ p := by
    intro p
    have hp : ν p / μ p ≤ K := le_iSup (fun q => ν q / μ q) p
    by_cases hμ : μ p = 0
    · by_contra hν
      rw [hμ, ENNReal.div_zero fun h => hν (by rw [h]; exact zero_le)] at hp
      exact htop (top_le_iff.mp hp)
    · calc ν p = ν p / μ p * μ p := (ENNReal.div_mul_cancel hμ (μ.apply_ne_top p)).symm
        _ ≤ K * μ p := by gcongr
  refine ENNReal.div_le_of_le_mul ?_
  rw [PMF.expectENN, PMF.expectENN, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  rw [← mul_assoc]
  gcongr
  exact hdom p

/-- **The Bellman-consistent coefficient never exceeds the density ratio.**
Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
and real transition values, let $\gamma$ be a real number, $\pi$ a stochastic policy and
$\mathcal{F}$ a class of functions $S \times A \to \mathbb{R}$. For all distributions $\nu$ and
$\mu$ on $S \times A$,

$$
\mathscr{C}(\nu; \mu, \mathcal{F}, \pi) \le \lVert \nu / \mu \rVert_\infty
  = \sup_{(s, a)} \frac{\nu(s, a)}{\mu(s, a)},
$$

where, as in the coefficient, $0 / 0 = 0$ and $u / 0 = \infty$ for $u > 0$.

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6, Section 2, the inequality
after Definition 1, stated there for every policy and every class. -/
theorem bellmanConsistentDistributionShift_le_iSup_div (M : MDP S A ℝ) (γ : ℝ)
    (ν μ : PMF (S × A)) (F : Set (S × A → ℝ)) (π : StochasticPolicy S A) :
    bellmanConsistentDistributionShift M γ ν μ F π ≤ ⨆ p, ν p / μ p :=
  iSup₂_le fun _ _ => expectENN_div_expectENN_le_iSup_div ν μ _

-- For a finite nonempty class the supremum is a maximum, attained at some `f ∈ F`.
theorem exists_mem_bellmanConsistentDistributionShift_eq (M : MDP S A ℝ) (γ : ℝ)
    (ν μ : PMF (S × A)) {F : Set (S × A → ℝ)} (hF : F.Finite) (hne : F.Nonempty)
    (π : StochasticPolicy S A) :
    ∃ f ∈ F, bellmanConsistentDistributionShift M γ ν μ F π =
      (ν.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)) /
        μ.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2) := by
  obtain ⟨f, hf, hmax⟩ := Set.exists_max_image F (fun f =>
    (ν.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)) /
      μ.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)) hF hne
  exact ⟨f, hf, le_antisymm (iSup₂_le hmax) (le_iSup₂ (f := fun g (_ : g ∈ F) =>
    (ν.expectENN fun p => ENNReal.ofReal ((g p - stochQBellman M γ π g p) ^ 2)) /
      μ.expectENN fun p => ENNReal.ofReal ((g p - stochQBellman M γ π g p) ^ 2)) f hf)⟩

/-! ## The action value as the fixed point of the Bellman operator -/

variable [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ}

-- `Q^π` is the unique fixed point of `T^π`: `T^π Q = Q` exactly when `Q = Q^π`.
theorem stochQBellman_eq_self_iff (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (Q : S × A → ℝ) :
    stochQBellman M γ π Q = Q ↔ Q = Function.uncurry (stochQValue hM hγ0 hγ1 π) := by
  constructor
  · intro h
    have hV : π.expect Q = stochValue M γ hM hγ0 hγ1 π := by
      refine eq_stochValue hM hγ0 hγ1 π fun s => ?_
      conv_lhs => rw [StochasticPolicy.expect, ← h]
      simp only [stochQBellman_apply]
    funext p
    rw [← congrFun h p, stochQBellman_apply, hV]
    rfl
  · rintro rfl
    have hV : π.expect (Function.uncurry (stochQValue hM hγ0 hγ1 π)) =
        stochValue M γ hM hγ0 hγ1 π := by
      funext s
      rw [StochasticPolicy.expect, stochValue_eq hM hγ0 hγ1 π s]
      rfl
    funext p
    rw [stochQBellman_apply, hV]
    rfl

/-! ## Evaluation through the occupancy -/

omit [Fintype S] [DecidableEq S] in
-- The probabilities of a stochastic policy form a row-stochastic matrix.
theorem StochasticPolicy.isRowStochastic_prob (π : StochasticPolicy S A) :
    IsRowStochastic π.prob :=
  ⟨π.prob_nonneg, π.sum_prob⟩

-- The normalized discounted state-action occupancy `d_π` of `π` from `s₀`, as a probability
-- mass function: its mass at `(s, a)` is `occupancy` with the initial mass `1` at `s₀`.
noncomputable def occupancyPMF (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (s₀ : S) : PMF (S × A) :=
  PMF.ofFintype (fun p => ENNReal.ofReal (MarkovDecision.occupancy M γ hM hγ0 hγ1 π.prob
    π.isRowStochastic_prob (Pi.single s₀ 1) p)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => MarkovDecision.occupancy_nonneg hM hγ0 hγ1
        π.isRowStochastic_prob (fun s => by simp only [Pi.single_apply]; split_ifs <;> norm_num) p,
        MarkovDecision.sum_occupancy hM hγ0 hγ1 π.isRowStochastic_prob (by simp),
        ENNReal.ofReal_one])

theorem occupancyPMF_apply (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (s₀ : S) (p : S × A) :
    occupancyPMF hM hγ0 hγ1 π s₀ p = ENNReal.ofReal (MarkovDecision.occupancy M γ hM hγ0 hγ1 π.prob
      π.isRowStochastic_prob (Pi.single s₀ 1) p) :=
  PMF.ofFintype_apply _ _

-- **Telescoping**: `f(s₀, π) - V^π(s₀) = (1 - γ)⁻¹ 𝔼_{d_π}[f - T^π f]`.
theorem expect_sub_stochValue_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (f : S × A → ℝ) (s₀ : S) :
    π.expect f s₀ - stochValue M γ hM hγ0 hγ1 π s₀ =
      (1 - γ)⁻¹ * ∑ p, MarkovDecision.occupancy M γ hM hγ0 hγ1 π.prob π.isRowStochastic_prob
        (Pi.single s₀ 1) p * (f p - stochQBellman M γ π f p) := by
  have hP := isRowStochastic_stateKernel hM π.isRowStochastic_prob
  set c : S → ℝ := fun s => ∑ a, π.prob s a * (f (s, a) - stochQBellman M γ π f (s, a)) with hc
  have hD : (fun s => π.expect f s - stochValue M γ hM hγ0 hγ1 π s) =
      chainValue (stateKernel M π.prob) hP γ hγ0 hγ1 c := by
    refine eq_chainValue hP hγ0 hγ1 fun s => ?_
    have hV : stochValue M γ hM hγ0 hγ1 π s = policyReward M π s +
        γ * ∑ s', policyKernel M π s s' * stochValue M γ hM hγ0 hγ1 π s' :=
      mrpValue_eq _ hγ0 hγ1 _ s
    have hT : ∑ a, π.prob s a * stochQBellman M γ π f (s, a) = policyReward M π s +
        γ * ∑ s', policyKernel M π s s' * π.expect f s' := by
      simp only [stochQBellman_apply]
      exact sum_prob_mul_qValue π _ s
    have hc' : c s = π.expect f s - ∑ a, π.prob s a * stochQBellman M γ π f (s, a) := by
      simp only [hc, StochasticPolicy.expect, mul_sub, Finset.sum_sub_distrib]
    change _ = c s + γ * ∑ s', policyKernel M π s s' * (π.expect f s' -
      stochValue M γ hM hγ0 hγ1 π s')
    rw [hc', hT, hV]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hsum := sum_mul_chainValue hP hγ0 hγ1 (Pi.single s₀ 1) c
  rw [← hD] at hsum
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hsum
  rw [hsum]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [MarkovDecision.occupancy]
  ring

-- Jensen's inequality for the square: `(∑ i, w i x i)² ≤ ∑ i, w i x i²` for weights summing to
-- `1`.
private theorem sq_sum_mul_le_sum_mul_sq {ι : Type*} [Fintype ι] {w x : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : (∑ i, w i * x i) ^ 2 ≤ ∑ i, w i * x i ^ 2 := by
  set m := ∑ i, w i * x i with hm
  clear_value m
  have h0 : 0 ≤ ∑ i, w i * (x i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
  have hexp : ∑ i, w i * (x i - m) ^ 2 =
      ∑ i, w i * x i ^ 2 - 2 * m * ∑ i, w i * x i + m ^ 2 * ∑ i, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, ← hm, hw1] at h0
  nlinarith

/-- **A finite Bellman-consistent coefficient at the occupancy bounds the evaluation error.**
Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
and transition probabilities $P(s' \mid s, a)$, let $0 \le \gamma < 1$, let $\pi$ be a stochastic
policy with value $V^\pi$ and let $s_0$ be a state. Let $d_\pi$ be the normalized discounted
state-action occupancy of $\pi$ from $s_0$ (`occupancy`, from the initial mass $1$ at $s_0$), let
$\mu$ be a distribution on $S \times A$ and let $\mathcal{F}$ be a class of functions
$S \times A \to \mathbb{R}$ with $\mathscr{C}(d_\pi; \mu, \mathcal{F}, \pi) < \infty$. Then every
$f \in \mathcal{F}$ estimates $V^\pi(s_0)$ by $f(s_0, \pi) = \sum_a \pi(a \mid s_0)\, f(s_0, a)$
with error

$$
\lvert f(s_0, \pi) - V^\pi(s_0) \rvert \le \frac{1}{1 - \gamma}
  \sqrt{\mathscr{C}(d_\pi; \mu, \mathcal{F}, \pi)\,
    \lVert f - \mathcal{T}^\pi f \rVert_{2,\mu}^2}.
$$

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6: Section 2 remarks after
Definition 1 that a small $\mathscr{C}(d_\pi; \mu, \mathcal{F}, \pi)$ enables accurate policy
evaluation for $\pi$ using data collected under $\mu$, and the proof of Theorem 3.1
(Appendix B.1) combines the telescoping identity
$f(s_0, \pi) - J(\pi) = (1 - \gamma)^{-1} \mathbb{E}_{d_\pi}[f - \mathcal{T}^\pi f]$ with the
Cauchy–Schwarz inequality. The source does not state this inequality. -/
theorem abs_expect_sub_stochValue_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (s₀ : S) (μ : PMF (S × A)) {F : Set (S × A → ℝ)}
    (hC : bellmanConsistentDistributionShift M γ (occupancyPMF hM hγ0 hγ1 π s₀) μ F π ≠ ⊤)
    {f : S × A → ℝ} (hf : f ∈ F) :
    |π.expect f s₀ - stochValue M γ hM hγ0 hγ1 π s₀| ≤
      √((bellmanConsistentDistributionShift M γ (occupancyPMF hM hγ0 hγ1 π s₀) μ F π).toReal *
        (μ.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)).toReal) /
        (1 - γ) := by
  set C := bellmanConsistentDistributionShift M γ (occupancyPMF hM hγ0 hγ1 π s₀) μ F π with hCdef
  set g : S × A → ℝ := fun p => f p - stochQBellman M γ π f p with hg
  set w : S × A → ℝ := fun p => MarkovDecision.occupancy M γ hM hγ0 hγ1 π.prob
    π.isRowStochastic_prob (Pi.single s₀ 1) p with hwdef
  set u := (occupancyPMF hM hγ0 hγ1 π s₀).expectENN fun p => ENNReal.ofReal (g p ^ 2) with hudef
  set W := μ.expectENN fun p => ENNReal.ofReal (g p ^ 2) with hWdef
  have hw0 : ∀ p, 0 ≤ w p := fun p => MarkovDecision.occupancy_nonneg hM hγ0 hγ1 _
    (fun s => by simp only [Pi.single_apply]; split_ifs <;> norm_num) p
  have hw1 : ∑ p, w p = 1 := MarkovDecision.sum_occupancy hM hγ0 hγ1 _ (by simp)
  have hWtop : W ≠ ⊤ := by
    rw [hWdef, PMF.expectENN_eq_sum]
    exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top (μ.apply_ne_top p)
      ENNReal.ofReal_ne_top
  have hratio : u / W ≤ C := le_iSup₂ (f := fun f (_ : f ∈ F) =>
    ((occupancyPMF hM hγ0 hγ1 π s₀).expectENN fun p =>
      ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)) /
      μ.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)) f hf
  have huW : u ≤ C * W := by
    by_cases hW0 : W = 0
    · have hu0 : u = 0 := by
        by_contra hu
        rw [hW0, ENNReal.div_zero hu] at hratio
        exact hC (top_le_iff.mp hratio)
      rw [hu0]
      exact zero_le
    · exact (ENNReal.div_le_iff hW0 hWtop).mp hratio
  have hu : u.toReal = ∑ p, w p * g p ^ 2 := by
    rw [hudef, PMF.expectENN_eq_sum]
    simp only [occupancyPMF_apply]
    rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (sq_nonneg (g p))),
      ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hw0 p) (sq_nonneg (g p))]
    congr 1
    exact Finset.sum_congr rfl fun p _ => (ENNReal.ofReal_mul (hw0 p)).symm
  have hJ : (∑ p, w p * g p) ^ 2 ≤ ∑ p, w p * g p ^ 2 := sq_sum_mul_le_sum_mul_sq hw0 hw1
  have hCW : ∑ p, w p * g p ^ 2 ≤ C.toReal * W.toReal := by
    rw [← hu, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hWtop) huW
  have habs : |∑ p, w p * g p| ≤ √(C.toReal * W.toReal) := Real.abs_le_sqrt (hJ.trans hCW)
  have h1γ : 0 < 1 - γ := by linarith
  rw [expect_sub_stochValue_eq hM hγ0 hγ1 π f s₀, abs_mul, abs_of_pos (inv_pos.mpr h1γ),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr h1γ.le)

/-! ## Single-policy concentrability -/

private theorem occupancy_congr (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π π' : S → A → ℝ} (h : π = π') (hπ : IsRowStochastic π) (hπ' : IsRowStochastic π')
    {μ μ' : S → ℝ} (hμ : μ = μ') (p : S × A) :
    MarkovDecision.occupancy M γ hM hγ0 hγ1 π hπ μ p =
      MarkovDecision.occupancy M γ hM hγ0 hγ1 π' hπ' μ' p := by
  subst h hμ
  rfl

/-- **Single-policy concentrability bounds the Bellman-consistent coefficient at the occupancy.**
Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
and transition probabilities, let $0 \le \gamma < 1$, let $\sigma : S \to A$ be a deterministic
policy, $s_0$ a state, $\mu$ a distribution on $S \times A$ and $\mathcal{F}$ a class of
functions $S \times A \to \mathbb{R}$. With $d_\sigma$ the normalized discounted state-action
occupancy of $\sigma$ from $s_0$,

$$
\mathscr{C}(d_\sigma; \mu, \mathcal{F}, \sigma) \le C^\sigma
  = \max_{(s, a)} \frac{d_\sigma(s, a)}{\mu(s, a)},
$$

the single-policy concentrability coefficient of $\sigma$ from $s_0$
(`singlePolicyConcentrability`, with $0 / 0 = 0$ and $u / 0 = \infty$ for $u > 0$). So a finite
single-policy concentrability coefficient keeps the Bellman-consistent coefficient at the
occupancy finite, for every class $\mathcal{F}$.

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6, Section 2, the inequality
after Definition 1, here with $\nu = d_\sigma$. The source does not compare the coefficient with
single-policy concentrability. -/
theorem bellmanConsistentDistributionShift_occupancyPMF_le_singlePolicyConcentrability
    [DecidableEq A] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) (s₀ : S)
    (μ : PMF (S × A)) (F : Set (S × A → ℝ)) :
    bellmanConsistentDistributionShift M γ (occupancyPMF hM hγ0 hγ1 (ofDet σ) s₀) μ F (ofDet σ) ≤
      singlePolicyConcentrability M γ hM hγ0 hγ1 σ (PMF.pure s₀) μ := by
  refine (bellmanConsistentDistributionShift_le_iSup_div M γ _ μ F _).trans_eq ?_
  rw [singlePolicyConcentrability, Finset.sup_univ_eq_iSup]
  refine iSup_congr fun p => ?_
  rw [occupancyPMF_apply, occupancy_congr hM hγ0 hγ1 (π' := detPolicy σ)
    (funext fun s => funext fun a => by rw [ofDet_prob]; rfl) _ (isRowStochastic_detPolicy σ)
    (μ' := fun s => (PMF.pure s₀ s).toReal)
    (funext fun s => by simp [Pi.single_apply, PMF.pure_apply, apply_ite ENNReal.toReal]) p]

/-! ## The coefficient can be far below the density ratio -/

private theorem stochQValue_mem_Icc_of_reward (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Rmax : ℝ} (hr : ∀ s a, M.reward s a ∈ Set.Icc 0 Rmax) (π : StochasticPolicy S A) (s : S)
    (a : A) : stochQValue hM hγ0 hγ1 π s a ∈ Set.Icc 0 (Rmax / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hr0 : 0 ≤ policyReward M π := fun s =>
    Finset.sum_nonneg fun a _ => mul_nonneg (π.prob_nonneg s a) (hr s a).1
  have hr1 : policyReward M π ≤ fun _ => Rmax := fun s => by
    calc policyReward M π s ≤ ∑ a, π.prob s a * Rmax :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr s a).2 (π.prob_nonneg s a)
      _ = Rmax := by rw [← Finset.sum_mul, π.sum_prob, one_mul]
  have hV0 : ∀ s', 0 ≤ stochValue M γ hM hγ0 hγ1 π s' := fun s' =>
    mrpValue_nonneg (policyKernel_mem hM π) hγ0 hγ1 hr0 s'
  have hV1 : ∀ s', stochValue M γ hM hγ0 hγ1 π s' ≤ Rmax / (1 - γ) := fun s' => by
    have := mrpValue_mono (policyKernel_mem hM π) hγ0 hγ1 hr1 s'
    rwa [mrpValue_const] at this
  have hPV0 : 0 ≤ ∑ s', M.prob s a s' * stochValue M γ hM hγ0 hγ1 π s' :=
    Finset.sum_nonneg fun s' _ => mul_nonneg (hM.1 s a s') (hV0 s')
  have hPV1 : ∑ s', M.prob s a s' * stochValue M γ hM hγ0 hγ1 π s' ≤ Rmax / (1 - γ) := by
    calc ∑ s', M.prob s a s' * stochValue M γ hM hγ0 hγ1 π s'
        ≤ ∑ s', M.prob s a s' * (Rmax / (1 - γ)) :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hV1 s') (hM.1 s a s')
      _ = Rmax / (1 - γ) := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
  refine ⟨add_nonneg (hr s a).1 (mul_nonneg hγ0 hPV0), ?_⟩
  calc M.reward s a + γ * ∑ s', M.prob s a s' * stochValue M γ hM hγ0 hγ1 π s'
      ≤ Rmax + γ * (Rmax / (1 - γ)) :=
        add_le_add (hr s a).2 (mul_le_mul_of_nonneg_left hPV1 hγ0)
    _ = Rmax / (1 - γ) := by
        field_simp
        ring

/-- **The Bellman-consistent coefficient can be far below the density ratio.**
Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, rewards in
$[0, R_{\max}]$ and transition probabilities, let $0 \le \gamma < 1$ and let $\pi$ be a
stochastic policy with action value $Q^\pi$. Then $Q^\pi$ takes values in $[0, V_{\max}]$, where
$V_{\max} = R_{\max} / (1 - \gamma)$, and for all distributions $\nu$ and $\mu$ on $S \times A$
the class $\{Q^\pi\}$ has $\mathscr{C}(\nu; \mu, \{Q^\pi\}, \pi) = 0$. If moreover
$\nu(s, a) > 0 = \mu(s, a)$ at some pair $(s, a)$, then $\lVert \nu / \mu \rVert_\infty = \infty$.

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6, Section 2, after
Definition 1: the coefficient can be tighter than $\lVert \nu / \mu \rVert_\infty$, since even
disparate distributions may admit transfer when $\pi$ and $\mathcal{F}$ do not detect their
difference. The source gives no example; this one is not taken from it. -/
theorem bellmanConsistentDistributionShift_singleton_stochQValue (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Rmax : ℝ} (hr : ∀ s a, M.reward s a ∈ Set.Icc 0 Rmax)
    (π : StochasticPolicy S A) (ν μ : PMF (S × A)) {p : S × A} (hμ : μ p = 0) (hν : ν p ≠ 0) :
    (∀ q, Function.uncurry (stochQValue hM hγ0 hγ1 π) q ∈ Set.Icc 0 (Rmax / (1 - γ))) ∧
      bellmanConsistentDistributionShift M γ ν μ {Function.uncurry (stochQValue hM hγ0 hγ1 π)}
        π = 0 ∧
      ⨆ q, ν q / μ q = ⊤ := by
  refine ⟨fun q => stochQValue_mem_Icc_of_reward hM hγ0 hγ1 hr π q.1 q.2, ?_, ?_⟩
  · have hfix := (stochQBellman_eq_self_iff hM hγ0 hγ1 π _).mpr rfl
    rw [bellmanConsistentDistributionShift, _root_.iSup_singleton, hfix]
    simp [PMF.expectENN_eq_sum]
  · exact top_le_iff.mp (le_iSup_of_le p (by rw [hμ, ENNReal.div_zero hν]))

/-! ## Linear MDPs -/

-- The feature covariance `Σ_μ = ∑ (s, a), μ(s, a) φ(s, a) φ(s, a)ᵀ` of the feature map `φ`
-- under `μ`.
noncomputable def featureCovariance {d : ℕ} (φ : S → A → Fin d → ℝ) (μ : PMF (S × A)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ p : S × A, (μ p).toReal • vecMulVec (φ p.1 p.2) (φ p.1 p.2)

omit [DecidableEq S] in
-- The feature covariance is symmetric.
theorem isHermitian_featureCovariance {d : ℕ} (φ : S → A → Fin d → ℝ) (μ : PMF (S × A)) :
    (featureCovariance φ μ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [featureCovariance, Matrix.sum_apply, vecMulVec_apply, mul_comm]

omit [DecidableEq S] in
-- The quadratic form of the feature covariance is the second moment of `φᵀ v` under `μ`.
theorem dotProduct_featureCovariance_mulVec {d : ℕ} (φ : S → A → Fin d → ℝ) (μ : PMF (S × A))
    (v : Fin d → ℝ) :
    v ⬝ᵥ (featureCovariance φ μ *ᵥ v) = ∑ p, (μ p).toReal * (φ p.1 p.2 ⬝ᵥ v) ^ 2 := by
  rw [featureCovariance, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm v]
  ring

-- A lower bound `κ` on the eigenvalues of a real symmetric matrix bounds its quadratic form.
private theorem mul_dotProduct_self_le_of_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) {κ : ℝ} (h : ∀ i, κ ≤ hB.eigenvalues i)
    (v : n → ℝ) : κ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  have hpsd : (B - κ • 1).PosSemidef := by
    have key : B - κ • 1 = Unitary.conjStarAlgAut ℝ _ hB.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hB.eigenvalues) - κ • 1) := by
      rw [map_sub, map_smul, map_one, ← hB.spectral_theorem]
    have hd : diagonal (RCLike.ofReal ∘ hB.eigenvalues) - κ • (1 : Matrix n n ℝ) =
        diagonal fun i => hB.eigenvalues i - κ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    rw [key, hd]
    simp only [Unitary.conjStarAlgAut_apply, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff]
    exact posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (h i)
  have := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

omit [DecidableEq S] in
/-- **In linear MDPs, spectral coverage bounds the Bellman-consistent coefficient.**
Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, let $\gamma$
be a real number and $\pi$ a stochastic policy, and let $\phi : S \times A \to \mathbb{R}^d$ be a
feature map in which $M$ is linear: $P(s' \mid s, a) = \phi(s, a)^{\mathsf T} \psi(s')$ and
$r(s, a) = \phi(s, a)^{\mathsf T} \theta$ for some $\psi : S \to \mathbb{R}^d$ and
$\theta \in \mathbb{R}^d$. Let $\mathcal{F}$ be a class of linear functions
$(s, a) \mapsto \phi(s, a)^{\mathsf T} w$ (`linearQClass`) and $\mu$ a distribution on
$S \times A$ with feature covariance
$\Sigma_\mu = \sum_{(s, a)} \mu(s, a)\, \phi(s, a) \phi(s, a)^{\mathsf T}$, and suppose that every
eigenvalue of $\Sigma_\mu$ is at least $\kappa > 0$ and that
$\lVert \phi(s, a) \rVert_2^2 \le B$ for all $(s, a)$. Then for every distribution $\nu$ on
$S \times A$,

$$
\mathscr{C}(\nu; \mu, \mathcal{F}, \pi) \le \frac{B}{\kappa}.
$$

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6: Section 2 remarks after
Definition 1 that in linear MDPs boundedness of the coefficient for all admissible $\nu$ follows
from the standard coverage assumption on the spectrum of the feature covariance under $\mu$, and
Section 3.1, Definition 2, takes $\mathcal{F}$ linear in the features, with
$\lVert \phi(s, a) \rVert_2 \le 1$. The source does not state the bound $B / \kappa$. -/
theorem bellmanConsistentDistributionShift_le_of_linear {d : ℕ} (φ : S → A → Fin d → ℝ)
    (θ : Fin d → ℝ) (ψ : S → Fin d → ℝ) (hP : ∀ s a s', M.prob s a s' = φ s a ⬝ᵥ ψ s')
    (hr : ∀ s a, M.reward s a = φ s a ⬝ᵥ θ) {F : Set (S × A → ℝ)}
    (hF : F ⊆ Function.uncurry '' linearQClass φ) (μ : PMF (S × A)) {κ : ℝ} (hκ : 0 < κ)
    (hcov : ∀ i, κ ≤ (isHermitian_featureCovariance φ μ).eigenvalues i) {B : ℝ}
    (hB : ∀ s a, φ s a ⬝ᵥ φ s a ≤ B) (π : StochasticPolicy S A) (ν : PMF (S × A)) :
    bellmanConsistentDistributionShift M γ ν μ F π ≤ ENNReal.ofReal (B / κ) := by
  refine iSup₂_le fun f hf => ?_
  obtain ⟨Q, hQ, rfl⟩ := hF hf
  obtain ⟨w, hw⟩ := mem_linearQClass.mp hQ
  set v : Fin d → ℝ := w - θ - γ • ∑ s', π.expect (Function.uncurry Q) s' • ψ s' with hv
  have hres : ∀ p, Function.uncurry Q p - stochQBellman M γ π (Function.uncurry Q) p =
      φ p.1 p.2 ⬝ᵥ v := by
    rintro ⟨s, a⟩
    rw [stochQBellman_apply, qValue, Function.uncurry_apply_pair, hw, hr]
    simp only [hP, hv, dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun x _ => mul_comm (φ s a ⬝ᵥ ψ x) (π.expect (Function.uncurry Q) x)]
    ring
  simp only [hres]
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hnum : (ν.expectENN fun p => ENNReal.ofReal ((φ p.1 p.2 ⬝ᵥ v) ^ 2)) ≤
      ENNReal.ofReal (B * (v ⬝ᵥ v)) := by
    rw [PMF.expectENN_eq_sum]
    calc ∑ p, ν p * ENNReal.ofReal ((φ p.1 p.2 ⬝ᵥ v) ^ 2)
        ≤ ∑ p, ν p * ENNReal.ofReal (B * (v ⬝ᵥ v)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          gcongr
          calc (φ p.1 p.2 ⬝ᵥ v) ^ 2 ≤ (φ p.1 p.2 ⬝ᵥ φ p.1 p.2) * (v ⬝ᵥ v) := by
                simpa only [dotProduct, sq] using
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (φ p.1 p.2) v
            _ ≤ B * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right (hB p.1 p.2) hvv
      _ = ENNReal.ofReal (B * (v ⬝ᵥ v)) := by
          rw [← Finset.sum_mul, ← tsum_fintype (L := .unconditional _), ν.tsum_coe, one_mul]
  have hden : ENNReal.ofReal (κ * (v ⬝ᵥ v)) ≤
      μ.expectENN fun p => ENNReal.ofReal ((φ p.1 p.2 ⬝ᵥ v) ^ 2) := by
    have hμ : (μ.expectENN fun p => ENNReal.ofReal ((φ p.1 p.2 ⬝ᵥ v) ^ 2)) =
        ENNReal.ofReal (∑ p, (μ p).toReal * (φ p.1 p.2 ⬝ᵥ v) ^ 2) := by
      rw [PMF.expectENN_eq_sum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top p)]
    rw [hμ, ← dotProduct_featureCovariance_mulVec]
    exact ENNReal.ofReal_le_ofReal
      (mul_dotProduct_self_le_of_le_eigenvalues (isHermitian_featureCovariance φ μ) hcov v)
  by_cases hv0 : v ⬝ᵥ v = 0
  · rw [hv0, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hnum
    rw [hnum, ENNReal.zero_div]
    exact zero_le
  · have hvpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hvv (Ne.symm hv0)
    calc (ν.expectENN fun p => ENNReal.ofReal ((φ p.1 p.2 ⬝ᵥ v) ^ 2)) /
          μ.expectENN (fun p => ENNReal.ofReal ((φ p.1 p.2 ⬝ᵥ v) ^ 2))
        ≤ ENNReal.ofReal (B * (v ⬝ᵥ v)) / ENNReal.ofReal (κ * (v ⬝ᵥ v)) :=
          ENNReal.div_le_div hnum hden
      _ = ENNReal.ofReal (B / κ) := by
          rw [← ENNReal.ofReal_div_of_pos (mul_pos hκ hvpos)]
          congr 1
          field_simp

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
