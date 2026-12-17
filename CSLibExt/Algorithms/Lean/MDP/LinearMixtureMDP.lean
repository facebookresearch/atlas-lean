/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Linear mixture Markov decision processes

`CountableEpisodicMDP S A H` is an inhomogeneous episodic Markov decision process on a countable
type of states `S` and a finite type of actions `A` with horizon `H`: at each stage `h : Fin H`, a
reward `M.reward h : S → A → ℝ` with values in `[0, 1]` and transition probabilities
`M.trans h : S → A → PMF S`. `CountableDiscountedMDP S A` is the discounted counterpart, with a
discount factor in `[0, 1)`. A feature map `φ : S → A → S → EuclideanSpace ℝ (Fin d)`, with
`φ s a s'` standing for `φ(s' | s, a)`, is admissible (`IsAdmissibleFeatureMap φ`) when, for
every `V : S → ℝ` with values in `[0, 1]` and every pair `(s, a)`, the family
`fun s' => V s' • φ s a s'` is summable and its sum `valueFeature φ V s a`, the vector
`φ_V(s, a)`, has norm at most `1`.

* `IsLinearMixtureMDP d B M`: there are an admissible `φ` and vectors `θ h` with `‖θ h‖ ≤ B` such
  that `(M.trans h s a s').toReal = ⟪φ s a s', θ h⟫_ℝ` for all `h s a s'`.
* `IsDiscountedLinearMixtureMDP d B M`: the same for a discounted process, with one vector `θ`.
* `linear_mixture_moments`: if `φ` is admissible and the kernels are linear in `φ` with
  parameters `θ`, then for every bounded `V` the expectation `(M.trans h s a).expect V`
  (`PMF.expect`) is the absolutely convergent series `∑' s', (M.trans h s a s').toReal * V s'`,
  which is `⟪valueFeature φ V s a, θ h⟫_ℝ`; applied to `V ^ 2` this makes the second moment
  linear in `θ h` too and gives the conditional variance
  `⟪φ_{V²}(s, a), θ h⟫_ℝ - ⟪φ_V(s, a), θ h⟫_ℝ ^ 2`.
* `linear_mixture_variance_not_linear`: the conditional variance is not linear in `θ h`. For
  every `B > 1` there are admissible features on two states and one action, and a `V` with values
  in `[0, 1]`, such that no vector `w` gives the variance as `⟪w, θ h⟫_ℝ` for all the
  `B`-bounded processes with these features: three of them, with `θ h = (1, y)` for `y = 0` and
  `y = ±δ`, have variance `(1 - y ^ 2) / 4`, which no `w 0 + w 1 * y` matches.

An admissible feature map makes `fun s' => V s' • φ s a s'` summable for every bounded `V`
(`IsAdmissibleFeatureMap.summable`): with `V = 1` it makes `φ s a` summable, hence absolutely
summable, as `EuclideanSpace ℝ (Fin d)` is finite-dimensional. The example needs `B > 1`: a
`B`-bounded linear mixture MDP with a state, an action and a stage has `1 ≤ B`
(`one_le_of_isLinearMixtureMDP`), since `1 = ⟪φ_1(s, a), θ h⟫_ℝ ≤ ‖φ_1(s, a)‖ * ‖θ h‖`.

## References

D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for Linear
Mixture Markov Decision Processes*, Conference on Learning Theory (COLT 2021), PMLR
134:4532–4576; arXiv:2012.08507v2, Section 3 (Eq. (3.3), Definitions 3.1 and 3.2), Sections 4.1
and 5.1, and Eq. (5.4).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open scoped InnerProductSpace ENNReal

/-- **Episodic Markov decision process with stage-dependent transitions.** Let $\mathcal{S}$ be a
countable (finite or countably infinite) set of states and $\mathcal{A}$ a finite set of actions,
either of which may be empty, and let $H \in \mathbb{N}$ be a horizon, $H = 0$ included. An episodic
Markov decision process $M(\mathcal{S}, \mathcal{A}, H, \{r_h\}, \{P_h\})$ with horizon $H$ and
stage-dependent transitions consists, for each of its stages $h = 0, \dots, H - 1$, of a
deterministic reward $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and of transition
probabilities $P_h(\cdot \mid s, a)$, a probability mass function on $\mathcal{S}$ for each pair
$(s, a) \in \mathcal{S} \times \mathcal{A}$.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2,
Section 3 (p. 5), which calls it an inhomogeneous, episodic MDP and numbers its stages
$h = 1, \dots, H$ for a horizon $H \ge 1$; C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan,
*Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2 (p. 4), which take finite sets of
states and actions and a horizon $H \ge 1$. -/
structure CountableEpisodicMDP (S A : Type*) [Countable S] [Finite A] (H : ℕ) where
  /-- The reward `reward h s a` of action `a` in state `s` at stage `h`. -/
  reward : Fin H → S → A → ℝ
  /-- Every reward lies in `[0, 1]`. -/
  reward_mem_Icc : ∀ h s a, reward h s a ∈ Set.Icc (0 : ℝ) 1
  /-- The distribution `trans h s a` of the next state after action `a` in state `s` at
  stage `h`. -/
  trans : Fin H → S → A → PMF S

/-- **Discounted MDP on countably many states.** Let $\mathcal{S}$ be a countable set of states
and $\mathcal{A}$ a finite set of actions. A discounted Markov decision process
$M(\mathcal{S}, \mathcal{A}, \gamma, r, P)$ consists of a discount factor $\gamma \in [0, 1)$, a
deterministic reward $r : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P(\cdot \mid s, a)$, a probability mass function on $\mathcal{S}$ for each pair
$(s, a) \in \mathcal{S} \times \mathcal{A}$.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2,
Section 3. -/
structure CountableDiscountedMDP (S A : Type*) [Countable S] [Finite A] where
  /-- The discount factor. -/
  discount : ℝ
  /-- The discount factor lies in `[0, 1)`. -/
  discount_mem_Ico : discount ∈ Set.Ico (0 : ℝ) 1
  /-- The reward `reward s a` of action `a` in state `s`. -/
  reward : S → A → ℝ
  /-- Every reward lies in `[0, 1]`. -/
  reward_mem_Icc : ∀ s a, reward s a ∈ Set.Icc (0 : ℝ) 1
  /-- The distribution `trans s a` of the next state after action `a` in state `s`. -/
  trans : S → A → PMF S

section Features

variable {S A : Type*} {d : ℕ}

-- The vector `φ_V(s, a) = ∑ s', V s' • φ s a s'` of a feature map `φ`, with `φ s a s'` standing
-- for `φ(s' | s, a)`, and a function `V` on states. As every `tsum`, it is `0` when the family is
-- not summable; `IsAdmissibleFeatureMap` asks for summability.
noncomputable def valueFeature (φ : S → A → S → EuclideanSpace ℝ (Fin d)) (V : S → ℝ) (s : S)
    (a : A) : EuclideanSpace ℝ (Fin d) :=
  ∑' s', V s' • φ s a s'

/-- **Admissible feature map of a linear mixture MDP.** Let $\mathcal{S}$ and $\mathcal{A}$ be sets
and $d \in \mathbb{N}$. A feature map $\phi$, which gives a vector
$\phi(s' \mid s, a) \in \mathbb{R}^d$ for all $s, s' \in \mathcal{S}$ and $a \in \mathcal{A}$, is
admissible if for every function $V : \mathcal{S} \to [0, 1]$ and every pair
$(s, a) \in \mathcal{S} \times \mathcal{A}$ the family $(V(s')\,\phi(s' \mid s, a))_{s' \in
\mathcal{S}}$ is summable in $\mathbb{R}^d$ and its sum
$\phi_V(s, a) = \sum_{s' \in \mathcal{S}} \phi(s' \mid s, a) V(s')$ has Euclidean norm
$\lVert \phi_V(s, a) \rVert_2 \le 1$.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2,
Eq. (3.3), for a countable set of states, where the sum is written with no convergence
condition. -/
def IsAdmissibleFeatureMap (φ : S → A → S → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ V : S → ℝ, (∀ s', V s' ∈ Set.Icc (0 : ℝ) 1) → ∀ s a,
    Summable (fun s' => V s' • φ s a s') ∧ ‖valueFeature φ V s a‖ ≤ 1

-- An admissible feature map makes `fun s' => V s' • φ s a s'` summable for every bounded `V`:
-- the constant function `1` makes `φ s a` summable, hence absolutely summable in finite
-- dimension, and `‖V s' • φ s a s'‖ ≤ C * ‖φ s a s'‖`.
theorem IsAdmissibleFeatureMap.summable {φ : S → A → S → EuclideanSpace ℝ (Fin d)}
    (hφ : IsAdmissibleFeatureMap φ) {V : S → ℝ} (hV : ∃ C, ∀ s', |V s'| ≤ C) (s : S) (a : A) :
    Summable fun s' => V s' • φ s a s' := by
  obtain ⟨C, hC⟩ := hV
  have h1 : Summable (φ s a) := by
    simpa using (hφ (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) s a).1
  refine Summable.of_norm_bounded ((summable_norm_iff.mpr h1).mul_left C) fun s' => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC s') (norm_nonneg _)

end Features

variable {S A : Type*} [Countable S] [Finite A] {H d : ℕ}

/-- **Inhomogeneous episodic B-bounded linear mixture MDP.** Let $\mathcal{S}$ be a countable set
of states, $\mathcal{A}$ a finite set of actions, $H, d \in \mathbb{N}$ and $B \in \mathbb{R}$, and
let $M$ be an inhomogeneous episodic Markov decision process on $\mathcal{S}$ and $\mathcal{A}$ with
horizon $H$, rewards $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition
probabilities $P_h(s' \mid s, a)$. Then $M$ is an inhomogeneous episodic $B$-bounded linear
mixture MDP of dimension $d$ if there are an admissible feature map $\phi$ into $\mathbb{R}^d$ and
vectors $\theta_h \in \mathbb{R}^d$ with $\lVert \theta_h \rVert_2 \le B$, one for each of the $H$
stages $h$, such that

$$
P_h(s' \mid s, a) = \langle \phi(s' \mid s, a), \theta_h \rangle
$$

for all states $s, s' \in \mathcal{S}$, actions $a \in \mathcal{A}$ and stages $h$. Here $\phi$ is
admissible if for every function $V : \mathcal{S} \to [0, 1]$ and every pair $(s, a)$ the family
$(V(s')\,\phi(s' \mid s, a))_{s' \in \mathcal{S}}$ is summable in $\mathbb{R}^d$ and its sum
$\phi_V(s, a) = \sum_{s' \in \mathcal{S}} \phi(s' \mid s, a) V(s')$ has
$\lVert \phi_V(s, a) \rVert_2 \le 1$.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2,
Definition 3.1 with the condition (3.3) on $\phi$. -/
def IsLinearMixtureMDP (d : ℕ) (B : ℝ) (M : CountableEpisodicMDP S A H) : Prop :=
  ∃ (φ : S → A → S → EuclideanSpace ℝ (Fin d)) (θ : Fin H → EuclideanSpace ℝ (Fin d)),
    IsAdmissibleFeatureMap φ ∧ (∀ h, ‖θ h‖ ≤ B) ∧
      ∀ h s a s', (M.trans h s a s').toReal = ⟪φ s a s', θ h⟫_ℝ

/-- **Discounted B-bounded linear mixture MDP.** Let $\mathcal{S}$ be a countable set of states,
$\mathcal{A}$ a finite set of actions, $d \in \mathbb{N}$ and $B \in \mathbb{R}$, and let $M$ be a
discounted Markov decision process on $\mathcal{S}$ and $\mathcal{A}$ with discount factor
$\gamma \in [0, 1)$, reward $r : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition
probabilities $P(s' \mid s, a)$. Then $M$ is a $B$-bounded discounted linear mixture MDP of
dimension $d$ if there are an admissible feature map $\phi$ into $\mathbb{R}^d$ and a vector
$\theta \in \mathbb{R}^d$ with $\lVert \theta \rVert_2 \le B$ such that
$P(s' \mid s, a) = \langle \phi(s' \mid s, a), \theta \rangle$ for all states
$s, s' \in \mathcal{S}$ and actions $a \in \mathcal{A}$. Here $\phi$ is admissible if for every
function $V : \mathcal{S} \to [0, 1]$ and every pair $(s, a)$ the family
$(V(s')\,\phi(s' \mid s, a))_{s' \in \mathcal{S}}$ is summable in $\mathbb{R}^d$ and its sum
$\phi_V(s, a) = \sum_{s' \in \mathcal{S}} \phi(s' \mid s, a) V(s')$ has
$\lVert \phi_V(s, a) \rVert_2 \le 1$.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2,
Definition 3.2 with the condition (3.3) on $\phi$. -/
def IsDiscountedLinearMixtureMDP (d : ℕ) (B : ℝ) (M : CountableDiscountedMDP S A) : Prop :=
  ∃ (φ : S → A → S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)),
    IsAdmissibleFeatureMap φ ∧ ‖θ‖ ≤ B ∧ ∀ s a s', (M.trans s a s').toReal = ⟪φ s a s', θ⟫_ℝ

-- Moving the inner product with `θ h` out of the summable series `φ_V(s, a)`: when the kernels
-- are linear in an admissible `φ`, the series `∑' s', P_h(s' | s, a) * V s'` of a bounded `V` is
-- `⟪φ_V(s, a), θ h⟫_ℝ`.
theorem tsum_mul_eq_inner_valueFeature {M : CountableEpisodicMDP S A H}
    {φ : S → A → S → EuclideanSpace ℝ (Fin d)} {θ : Fin H → EuclideanSpace ℝ (Fin d)}
    (hφ : IsAdmissibleFeatureMap φ)
    (hP : ∀ h s a s', (M.trans h s a s').toReal = ⟪φ s a s', θ h⟫_ℝ) {V : S → ℝ}
    (hV : ∃ C, ∀ s', |V s'| ≤ C) (h : Fin H) (s : S) (a : A) :
    ∑' s', (M.trans h s a s').toReal * V s' = ⟪valueFeature φ V s a, θ h⟫_ℝ := by
  rw [valueFeature, real_inner_comm, ← innerSL_apply_apply,
    ContinuousLinearMap.map_tsum _ (hφ.summable hV s a)]
  refine tsum_congr fun s' => ?_
  rw [innerSL_apply_apply, real_inner_smul_right, hP, real_inner_comm, mul_comm]

-- A `B`-bounded linear mixture MDP with a state, an action and a stage has `1 ≤ B`: with `V = 1`,
-- `1 = ∑' s', P_h(s' | s, a) = ⟪φ_1(s, a), θ h⟫_ℝ ≤ ‖φ_1(s, a)‖ * ‖θ h‖ ≤ B`. So the processes
-- that `linear_mixture_variance_not_linear` quantifies over exist only for `B ≥ 1`.
theorem one_le_of_isLinearMixtureMDP [Nonempty S] [Nonempty A] {B : ℝ}
    {M : CountableEpisodicMDP S A H} (hM : IsLinearMixtureMDP d B M) (h : Fin H) : 1 ≤ B := by
  obtain ⟨φ, θ, hφ, hθ, hP⟩ := hM
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a⟩ := ‹Nonempty A›
  have h1 : ∑' s', (M.trans h s a s').toReal * (1 : ℝ) = 1 := by
    simp_rw [mul_one]
    rw [← ENNReal.tsum_toReal_eq fun s' => PMF.apply_ne_top _ s', PMF.tsum_coe, ENNReal.toReal_one]
  have hV : ∃ C, ∀ s' : S, |(fun _ => (1 : ℝ)) s'| ≤ C := ⟨1, fun _ => by simp⟩
  have hnorm := (hφ (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) s a).2
  calc (1 : ℝ) = ⟪valueFeature φ (fun _ => 1) s a, θ h⟫_ℝ :=
        h1.symm.trans (tsum_mul_eq_inner_valueFeature hφ hP hV h s a)
    _ ≤ ‖valueFeature φ (fun _ => 1) s a‖ * ‖θ h‖ := real_inner_le_norm _ _
    _ ≤ 1 * B := mul_le_mul hnorm (hθ h) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

section Moments

variable [MeasurableSpace S] [MeasurableSingletonClass S]

-- The expectation of a bounded `V` under a probability mass function on countably many states
-- is the series `∑' s', p s' * V s'`, which `PMF.expect_eq_tsum` gives for an integrable `V`.
private theorem expect_eq_tsum_of_bounded (p : PMF S) {V : S → ℝ} (hV : ∃ C, ∀ s', |V s'| ≤ C) :
    p.expect V = ∑' s', (p s').toReal * V s' := by
  obtain ⟨C, hC⟩ := hV
  have hint : MeasureTheory.Integrable V p.toMeasure :=
    MeasureTheory.Integrable.of_bound (measurable_of_countable V).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun s' => by simpa [Real.norm_eq_abs] using hC s')
  rw [PMF.expect_eq_tsum hint]
  simp only [smul_eq_mul]

/-- **One-step moments in a linear mixture MDP.** Let $\mathcal{S}$ be a countable set of states
carrying a σ-algebra in which singletons are measurable, $\mathcal{A}$ a finite set of actions and
$H, d \in \mathbb{N}$. Let $M$ be an inhomogeneous episodic Markov decision process on
$\mathcal{S}$ and $\mathcal{A}$ with horizon $H$, rewards in $[0, 1]$ and transition
probabilities $P_h(s' \mid s, a)$, let $\phi$ be an admissible feature map into $\mathbb{R}^d$
(for every $V : \mathcal{S} \to [0, 1]$ and every pair $(s, a)$ the family
$(V(s')\,\phi(s' \mid s, a))_{s'}$ is summable and its sum
$\phi_V(s, a) = \sum_{s'} \phi(s' \mid s, a) V(s')$ has $\lVert \phi_V(s, a) \rVert_2 \le 1$),
and let $\theta_h \in \mathbb{R}^d$, one for each stage $h$, satisfy
$P_h(s' \mid s, a) = \langle \phi(s' \mid s, a), \theta_h \rangle$ for all $s, s', a$ and $h$.
For a bounded $V : \mathcal{S} \to \mathbb{R}$ write
$(P_h V)(s, a) = \mathbb{E}_{s' \sim P_h(\cdot \mid s, a)}[V(s')]$ for its expectation under the
probability mass function $P_h(\cdot \mid s, a)$,
$\phi_V(s, a) = \sum_{s'} \phi(s' \mid s, a) V(s')$, and $V^2$ for the function
$s' \mapsto V(s')^2$. Then for every bounded $V : \mathcal{S} \to \mathbb{R}$, in particular every
$V : \mathcal{S} \to [0, 1]$, every stage $h$ and every pair $(s, a)$:

1. the families $(P_h(s' \mid s, a) V(s'))_{s'}$ and $(V(s')\,\phi(s' \mid s, a))_{s'}$ are
summable, and
$(P_h V)(s, a) = \sum_{s'} P_h(s' \mid s, a) V(s') = \langle \phi_V(s, a), \theta_h \rangle$;
2. $(P_h V^2)(s, a) = \langle \phi_{V^2}(s, a), \theta_h \rangle$;
3. the conditional variance is
$(P_h V^2)(s, a) - (P_h V)(s, a)^2 = \langle \phi_{V^2}(s, a), \theta_h \rangle -
\langle \phi_V(s, a), \theta_h \rangle^2$.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2,
Sections 4.1 and 5.1 for part 1 and Eq. (5.4) for parts 2 and 3, each stated there for the value
functions $V_{k, h+1}$ of its algorithm, which take values in $[0, H]$. -/
theorem linear_mixture_moments {M : CountableEpisodicMDP S A H}
    {φ : S → A → S → EuclideanSpace ℝ (Fin d)} {θ : Fin H → EuclideanSpace ℝ (Fin d)}
    (hφ : IsAdmissibleFeatureMap φ)
    (hP : ∀ h s a s', (M.trans h s a s').toReal = ⟪φ s a s', θ h⟫_ℝ) {V : S → ℝ}
    (hV : ∃ C, ∀ s', |V s'| ≤ C) (h : Fin H) (s : S) (a : A) :
    (Summable (fun s' => (M.trans h s a s').toReal * V s') ∧
        Summable (fun s' => V s' • φ s a s') ∧
        (M.trans h s a).expect V = ∑' s', (M.trans h s a s').toReal * V s' ∧
        ∑' s', (M.trans h s a s').toReal * V s' = ⟪valueFeature φ V s a, θ h⟫_ℝ) ∧
      (M.trans h s a).expect (fun s' => V s' ^ 2) =
        ⟪valueFeature φ (fun s' => V s' ^ 2) s a, θ h⟫_ℝ ∧
      (M.trans h s a).expect (fun s' => V s' ^ 2) - (M.trans h s a).expect V ^ 2 =
        ⟪valueFeature φ (fun s' => V s' ^ 2) s a, θ h⟫_ℝ -
          ⟪valueFeature φ V s a, θ h⟫_ℝ ^ 2 := by
  obtain ⟨C, hC⟩ := hV
  have hV2 : ∃ C, ∀ s', |V s' ^ 2| ≤ C := ⟨C ^ 2, fun s' => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC s') 2⟩
  have hsum : Summable fun s' => (M.trans h s a s').toReal * V s' := by
    have hp : Summable fun s' => (M.trans h s a s').toReal :=
      ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
    refine Summable.of_norm_bounded (hp.mul_right C) fun s' => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hC s') ENNReal.toReal_nonneg
  have h1 := expect_eq_tsum_of_bounded (M.trans h s a) ⟨C, hC⟩
  have h2 := tsum_mul_eq_inner_valueFeature hφ hP ⟨C, hC⟩ h s a
  have h3 := expect_eq_tsum_of_bounded (M.trans h s a) hV2
  have h4 := tsum_mul_eq_inner_valueFeature hφ hP hV2 h s a
  exact ⟨⟨hsum, hφ.summable ⟨C, hC⟩ s a, h1, h2⟩, h3.trans h4, by rw [h3, h4, h1, h2]⟩

end Moments

section VarianceNotLinear

-- The features of the two-state example: `φ(true | s, a) = (1/2, -1/2)` and
-- `φ(false | s, a) = (1/2, 1/2)`.
private noncomputable def exampleFeature : Bool → Unit → Bool → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ s' => if s' then !₂[1 / 2, -1 / 2] else !₂[1 / 2, 1 / 2]

private theorem isAdmissibleFeatureMap_exampleFeature : IsAdmissibleFeatureMap exampleFeature := by
  intro V hV s a
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  have h0 := hV true
  have h1 := hV false
  rw [← sq_le_one_iff₀ (norm_nonneg _), valueFeature, tsum_fintype, Fintype.sum_bool,
    EuclideanSpace.real_norm_sq_eq]
  simp only [exampleFeature, ↓reduceIte, Bool.false_eq_true]
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  nlinarith [h0.1, h0.2, h1.1, h1.2]

-- The distribution on `Bool` with mass `(1 - y) / 2` at `true` and `(1 + y) / 2` at `false`.
private noncomputable def exampleKernel (y : ℝ) (hy : |y| ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then (1 - y) / 2 else (1 + y) / 2)) (by
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
    congr 1
    ring)

private theorem exampleKernel_toReal (y : ℝ) (hy : |y| ≤ 1) (b : Bool) :
    (exampleKernel y hy b).toReal = if b then (1 - y) / 2 else (1 + y) / 2 := by
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  rw [exampleKernel, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

-- The episodic processes of the example: zero reward and the kernel `exampleKernel y hy` at every
-- stage, state and action.
private noncomputable def exampleMDP (H : ℕ) (y : ℝ) (hy : |y| ≤ 1) :
    CountableEpisodicMDP Bool Unit H where
  reward _ _ _ := 0
  reward_mem_Icc _ _ _ := ⟨le_rfl, zero_le_one⟩
  trans _ _ _ := exampleKernel y hy

/-- **Conditional variance in a linear mixture MDP is not linear in the parameter.** Let
$B > 1$. There are a feature map $\phi$ from a set $\mathcal{S}$ of two states and a single action
into $\mathbb{R}^2$, admissible (for every $V : \mathcal{S} \to [0, 1]$ and every pair $(s, a)$,
$\lVert \sum_{s'} \phi(s' \mid s, a) V(s') \rVert_2 \le 1$), and a function
$V : \mathcal{S} \to [0, 1]$ such that, for every horizon $H \in \mathbb{N}$, every stage $h$
and every pair $(s, a)$, no vector $w \in \mathbb{R}^2$ satisfies

$$
(P_h V^2)(s, a) - (P_h V)(s, a)^2 = \langle w, \theta_h \rangle
$$

for every inhomogeneous episodic Markov decision process on these states and this action with
horizon $H$, rewards in $[0, 1]$ and transition probabilities
$P_h(s' \mid s, a) = \langle \phi(s' \mid s, a), \theta_h \rangle$ for vectors
$\theta_h \in \mathbb{R}^2$ with $\lVert \theta_h \rVert_2 \le B$, one for each stage. Here
$(P_h f)(s, a)$ is the expectation of $f(s')$ for $s'$ distributed as $P_h(\cdot \mid s, a)$, and
$V^2$ is the function $s' \mapsto V(s')^2$.

Source: D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for
Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2,
Eq. (5.4), which writes the variance as
$\langle \phi_{V^2}(s, a), \theta_h \rangle - \langle \phi_V(s, a), \theta_h \rangle^2$ and
estimates its two terms separately; the source does not state the example. -/
theorem linear_mixture_variance_not_linear {B : ℝ} (hB : 1 < B) :
    ∃ (φ : Bool → Unit → Bool → EuclideanSpace ℝ (Fin 2)) (V : Bool → ℝ),
      IsAdmissibleFeatureMap φ ∧ (∀ s', V s' ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ (H : ℕ) (h : Fin H) (s : Bool) (a : Unit), ¬ ∃ w : EuclideanSpace ℝ (Fin 2),
          ∀ (M : CountableEpisodicMDP Bool Unit H) (θ : Fin H → EuclideanSpace ℝ (Fin 2)),
            (∀ h', ‖θ h'‖ ≤ B) →
            (∀ h' x b x', (M.trans h' x b x').toReal = ⟪φ x b x', θ h'⟫_ℝ) →
            (M.trans h s a).expect (fun s' => V s' ^ 2) - (M.trans h s a).expect V ^ 2 =
              ⟪w, θ h⟫_ℝ := by
  refine ⟨exampleFeature, fun b => if b then 1 else 0, isAdmissibleFeatureMap_exampleFeature,
    fun b => by cases b <;> simp, fun H h s a ⟨w, hw⟩ => ?_⟩
  -- The processes `exampleMDP H y hy` with parameters `θ h' = (1, y)`, for `|y| ≤ 1` and
  -- `1 + y ^ 2 ≤ B ^ 2`, have conditional variance `(1 - y ^ 2) / 4` of `V`, while
  -- `⟪w, (1, y)⟫_ℝ = w 0 + w 1 * y`.
  have key : ∀ y : ℝ, (hy : |y| ≤ 1) → 1 + y ^ 2 ≤ B ^ 2 →
      (1 - y ^ 2) / 4 = w 0 + w 1 * y := by
    intro y hy hyB
    have hθ : ∀ h' : Fin H, ‖(fun _ => !₂[1, y] : Fin H → EuclideanSpace ℝ (Fin 2)) h'‖ ≤ B := by
      intro h'
      have hB0 : 0 ≤ B := by linarith
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, one_pow]
      calc √(1 + y ^ 2) ≤ √(B ^ 2) := Real.sqrt_le_sqrt hyB
        _ = B := Real.sqrt_sq hB0
    have hP : ∀ h' x b x', ((exampleMDP H y hy).trans h' x b x').toReal =
        ⟪exampleFeature x b x', (fun _ => !₂[1, y] : Fin H → EuclideanSpace ℝ (Fin 2)) h'⟫_ℝ := by
      intro h' x b x'
      simp only [exampleMDP, exampleKernel_toReal, exampleFeature]
      cases x' <;> simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring
    have hvar := hw (exampleMDP H y hy) (fun _ => !₂[1, y]) hθ hP
    simp only [exampleMDP, PMF.expect_eq_sum, Fintype.sum_bool, exampleKernel_toReal] at hvar
    simp [PiLp.inner_apply, Fin.sum_univ_two] at hvar
    linear_combination hvar
  set δ := min 1 (B - 1) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδB : δ ≤ B - 1 := min_le_right _ _
  have hδsq : 1 + δ ^ 2 ≤ B ^ 2 := by nlinarith
  have e0 := key 0 (by simp) (by nlinarith)
  have e1 := key δ (by rw [abs_of_pos hδpos]; exact hδ1) hδsq
  have e2 := key (-δ) (by rw [abs_neg, abs_of_pos hδpos]; exact hδ1) (by rw [neg_sq]; exact hδsq)
  nlinarith

end VarianceNotLinear

end Cslib.Algorithms.Lean.MarkovDecision
