/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import MathlibExt.LinearAlgebra.Matrix.BoundedFactorizationRank
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# Witness rank of a class of models of a contextual decision process

A finite-horizon contextual decision process has contexts `X`, partitioned into levels
`𝒳₁, …, 𝒳_{H+1}` by a map `level : X → Fin (H + 1)` (a context `x` lies in `𝒳_{level x + 1}`),
and actions `A`. A model `M : ContextualDecisionProcess X A level` consists of an initial
distribution `P₀` on `𝒳₁`, transition laws `P_{x,a}` from each level to the next, and reward
laws `R(x, a)` on `[0, 1]`. Its optimal action values `Q_M` and values `V_M` are computed in `M`
by backward induction. Policies are supplied separately; a policy greedy for `Q_M` exists when
there are finitely many actions and at least one
(`ContextualDecisionProcess.exists_isOptimalPolicy`), but need not otherwise. One model `M⋆` is
the true environment.

## Main definitions

* `ContextualDecisionProcess X A level`: a model `M = (R, P)` of the process.
* `ContextualDecisionProcess.optValue`, `ContextualDecisionProcess.optActionValue`: `V_M` and
  `Q_M`, with `V_M = Q_M = 0` on the last level.
* `ContextualDecisionProcess.IsOptimalPolicy M π`: `π` is greedy for `Q_M`.
* `ContextualDecisionProcess.contextLaw M π h`: the law of the context reached by running the
  policy `π` for `h` steps in `M` from its initial distribution.
* `witnessedMisfit M⋆ π π' M' h 𝓕`: the witnessed model misfit
  `𝒲 = sup_{f ∈ 𝓕} E_{x_h ∼ π}[E_{M'} f(x_h, π' x_h, r, x') - E_{M⋆} f(x_h, π' x_h, r, x')]`,
  in `EReal`.
* `avgBellmanError M⋆ π π' M' h`: the average Bellman error
  `𝓔_B = E[Q_{M'}(x_h, a_h) - r_h - Q_{M'}(x_{h+1}, a_{h+1})]` in the true environment.
* `IsBellmanDominated M⋆ pol 𝓜 𝓕`: Bellman domination for a finite model class `𝓜` whose
  model `M` uses the policy `pol M`.
* `witnessRank M⋆ pol 𝓜 𝓕 κ β h`: the least `Matrix.boundedFactorizationRank B β` over the real
  matrices `B` indexed by `𝓜` with `κ 𝓔_B ≤ B ≤ 𝒲` entrywise; `maxWitnessRank` is its maximum
  over the steps.

## Main results

* `witnessedMisfit_eq_iSup_jointLaw`: for countably many contexts and actions, both with
  measurable singletons, and a class of bounded measurable test functions, `𝒲` is the supremum of
  the signed differences `E_{J'} f - E_{J⋆} f` between the joint laws `J'` and `J⋆` of
  `((x_h, a_h), (r, x'))` under `M'` and under `M⋆`, which share the law of `(x_h, a_h)`: a
  one-sided discrepancy, which for a symmetric class is also `sup_f |E_{J'} f - E_{J⋆} f|`, the
  integral probability metric of the class when it is nonempty.
* `witnessedMisfit_eq_integral_totalVariationDist`: for countably many contexts and actions, both
  with measurable singletons, and the class of all measurable test functions bounded by `1`, `𝒲`
  equals the average over `x_h` of the per-context suprema, and both equal the average of
  `‖R'∘P' - R⋆∘P⋆‖_TV = 2 sup_B |(R'∘P')(B) - (R⋆∘P⋆)(B)|`; one test function of the class
  attains the per-context bound at every context.
* `witnessedMisfit_le_avgPerContextMisfit`: for countably many contexts with measurable
  singletons and test functions bounded by a common constant, `𝒲` is at most the average of the
  per-context suprema; `exists_witnessedMisfit_lt_avgPerContextMisfit`: for a two-element
  symmetric class it can be `0` while that average is `2`.
* `avgBellmanError_le_witnessedMisfit`: for countably many contexts with measurable singletons,
  finitely many actions, an optimal policy `π'` of `M'` and a step `h < H`, `𝓔_B ≤ 𝒲` whenever
  `𝓕` contains a function equal to `r + V_{M'}(x')` for rewards `r ∈ [0, 1]`;
  `isBellmanDominated_of_forall_mem`: so a symmetric finite class of functions bounded by `2` that
  contains such a function for every model of `𝓜`, each with an optimal policy, satisfies Bellman
  domination.
* `IsBellmanDominated.witnessedMisfit_mem_witnessMatrices`: under Bellman domination, for a step
  `h < H` and `κ ∈ [0, 1]`, every `𝒲(M, M', h)` is real, the real matrix of these misfits lies
  in `𝒩_{κ,h}`, and the minimum defining the witness rank is attained.

## Implementation notes

* Steps are numbered from `0`: step `h` of this file, at which the context `x_h` has been reached
  after `h` transitions, is step `h + 1` of the source's numbering `1, …, H`.
* Contexts are discrete: initial and transition laws are probability mass functions. The
  definitions that take expectations over contexts (the values, the misfits, the Bellman error and
  what is built on them) assume that the singletons of `X` are measurable: then every bounded
  function of the context is integrable for a probability mass function, with the expected sum as
  its integral, whatever else the σ-algebra holds. The results that need it assume moreover that
  `X` is countable, so that every function of the context is measurable and a test function can
  be chosen separately at each context, and those on the class bounded by `1` and on the joint
  laws assume the same of `A`: countable, with measurable singletons. Rewards are real with
  arbitrary laws on `[0, 1]`.
* The optimal policies `π_M` enter the definitions as arguments: `pol M` is the policy used for
  the model `M`, and the results that need it assume `pol M` greedy for `Q_M`. The source's
  `π_M` is the greedy policy `argmax_a Q_M(x, a)` and leaves ties open.
* Test functions take every real reward, where the source's take rewards in `[0, 1]`, so
  `r + V_M(x')`, unbounded in `r`, is not bounded by `2` on their whole domain; the results on
  Bellman domination take any function equal to it for rewards in `[0, 1]`, where every reward
  law is concentrated.
* The source also assumes that the total reward is at most `1` almost surely; no definition or
  result here needs it.

## References

W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual
Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*,
Conference on Learning Theory (COLT 2019), PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1
and 2.2, Definition 3 with Eqs. (2)–(4), Assumption 2 and Definition 5.
-/
@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Model of a finite-horizon contextual decision process.** Let $\mathcal{X}$ be a set of
contexts partitioned into levels $\mathcal{X}_1, \dots, \mathcal{X}_{H+1}$, where a context $x$
lies in $\mathcal{X}_{\ell + 1}$ for $\ell = \mathrm{level}(x) \in \{0, \dots, H\}$, and let
$\mathcal{A}$ be a set of actions. A model $M = (R, P)$ of a contextual decision process on
$(\mathcal{X}, \mathcal{A})$ consists of
* an initial distribution $P_0$, a probability mass function on $\mathcal{X}$ supported on
  $\mathcal{X}_1$;
* for each context $x$ and action $a$, a transition law $P_{x,a}$, a probability mass function
  on $\mathcal{X}$, supported on $\mathcal{X}_{\ell + 2}$ when $x \in \mathcal{X}_{\ell + 1}$ with
  $\ell < H$;
* for each context $x$ and action $a$, a reward law $R(x, a)$, a probability measure on
  $\mathbb{R}$ giving probability $1$ to $[0, 1]$.

On the last level $\mathcal{X}_{H+1}$ there is no restriction on the destination level of a
transition; the conditions on the reward laws still apply.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2, which also
assume that the total reward is at most $1$ almost surely. -/
structure ContextualDecisionProcess (X A : Type*) {H : ℕ} (level : X → Fin (H + 1)) where
  /-- The initial distribution `P₀` of the first context. -/
  init : PMF X
  /-- The law `P_{x,a}` of the next context after action `a` in context `x`. -/
  trans : X → A → PMF X
  /-- The law `R(x, a)` of the reward of action `a` in context `x`. -/
  reward : X → A → Measure ℝ
  /-- Every reward law is a probability measure. -/
  isProbabilityMeasure_reward (x : X) (a : A) : IsProbabilityMeasure (reward x a)
  /-- Every reward lies in `[0, 1]` almost surely. -/
  ae_reward_mem_Icc (x : X) (a : A) : ∀ᵐ r ∂reward x a, r ∈ Set.Icc (0 : ℝ) 1
  /-- The initial distribution is supported on the first level. -/
  level_eq_zero_of_mem_support_init (x : X) : x ∈ init.support → level x = 0
  /-- From a level other than the last, transitions go to the next level. -/
  level_eq_succ_of_mem_support_trans (x : X) (a : A) (x' : X) : (level x : ℕ) < H →
    x' ∈ (trans x a).support → (level x' : ℕ) = level x + 1

namespace ContextualDecisionProcess

variable {X A : Type*} {H : ℕ} {level : X → Fin (H + 1)}

attribute [instance] ContextualDecisionProcess.isProbabilityMeasure_reward

section Values

variable [MeasurableSpace X] (M : ContextualDecisionProcess X A level)

-- The mean reward `E_{r ∼ R(x, a)} r` of action `a` in context `x`.
noncomputable def meanReward (x : X) (a : A) : ℝ :=
  ∫ r, r ∂M.reward x a

-- The law `R(x, a) ∘ P_{x,a}` of the reward and the next context `(r, x')` after action `a` in
-- context `x`, drawn independently.
noncomputable def stepLaw (x : X) (a : A) : Measure (ℝ × X) :=
  (M.reward x a).prod (M.trans x a).toMeasure

instance (x : X) (a : A) : IsProbabilityMeasure (M.stepLaw x a) := by
  unfold stepLaw
  infer_instance

-- The optimal value with `k` steps to go: `0` for `k = 0`, and one Bellman optimality backup of
-- the value with `k - 1` steps to go otherwise. The supremum over actions is `⨆` in `ℝ`.
noncomputable def valueToGo [MeasurableSingletonClass X] : ℕ → X → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x => ⨆ a, (M.meanReward x a + ∫ x', valueToGo k x' ∂(M.trans x a).toMeasure)

variable [MeasurableSingletonClass X]

-- The optimal action value with `k` steps to go.
noncomputable def actionValueToGo : ℕ → X → A → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => fun x a => M.meanReward x a + ∫ x', M.valueToGo k x' ∂(M.trans x a).toMeasure

/-- **Optimal value of a model of a contextual decision process.** Let $M$ be a model of a
contextual decision process with horizon $H$ on contexts $\mathcal{X}$, whose singletons are
measurable, and actions $\mathcal{A}$. Its optimal value $V_M(x)$ at a context
$x \in \mathcal{X}_{\ell + 1}$ is computed in $M$ by backward induction over the $H - \ell$
remaining steps: with $W_0 = 0$ and
$$
W_{k+1}(x) = \sup_{a \in \mathcal{A}} \Big( \mathbb{E}_{r \sim R(x, a)}[r] +
\mathbb{E}_{x' \sim P_{x,a}}[W_k(x')] \Big),
$$
$V_M(x) = W_{H - \ell}(x)$; in particular $V_M = 0$ on $\mathcal{X}_{H+1}$. The supremum is
Mathlib's `⨆` in $\mathbb{R}$, a maximum for finitely many actions and $0$ for none, and the
expectations are Bochner integrals, which for the bounded $W_k$ and the probability mass function
$P_{x,a}$ are the sums $\sum_{x'} P_{x,a}(x') W_k(x')$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2. -/
noncomputable def optValue (x : X) : ℝ :=
  M.valueToGo (H - level x) x

/-- **Optimal action value of a model of a contextual decision process.** Let $M$ be a model of a
contextual decision process with horizon $H$ on contexts $\mathcal{X}$, whose singletons are
measurable, and actions $\mathcal{A}$, with value $W_k$ after $k$ remaining steps as in its
optimal value. Its optimal action value at a context $x \in \mathcal{X}_{\ell + 1}$ and an action
$a$ is
$$
Q_M(x, a) = \mathbb{E}_{r \sim R(x, a)}[r] + \mathbb{E}_{x' \sim P_{x,a}}[W_{H - \ell - 1}(x')]
$$
for $\ell < H$, and $Q_M(x, a) = 0$ on the last level $\mathcal{X}_{H+1}$. The expectations are
Bochner integrals.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2, which
leave $Q_M$ on $\mathcal{X}_{H+1}$ undefined. -/
noncomputable def optActionValue (x : X) (a : A) : ℝ :=
  M.actionValueToGo (H - level x) x a

-- The optimal initial value `v_M = E_{x ∼ P₀} V_M(x)` predicted by `M`.
noncomputable def initialValue : ℝ :=
  ∫ x, M.optValue x ∂M.init.toMeasure

/-- **Optimal policy of a model of a contextual decision process.** Let $M$ be a model of a
contextual decision process on contexts $\mathcal{X}$, whose singletons are measurable, and
actions $\mathcal{A}$. A deterministic
policy $\pi : \mathcal{X} \to \mathcal{A}$ is an optimal policy of $M$ if it is greedy for the
optimal action value of $M$:
$$
Q_M(x, a) \le Q_M(x, \pi(x)) \quad \text{for every context } x \text{ and action } a.
$$

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 2.2, footnote 4
($\pi_M(x) = \operatorname{argmax}_a Q_M(x, a)$). -/
def IsOptimalPolicy (π : X → A) : Prop :=
  ∀ x a, M.optActionValue x a ≤ M.optActionValue x (π x)

end Values

/-- **Law of the context reached by a policy in a contextual decision process.** Let $M$ be a
model of a contextual decision process on contexts $\mathcal{X}$ and actions $\mathcal{A}$ and
$\pi : \mathcal{X} \to \mathcal{A}$ a deterministic policy. The law of the context $x_h$ reached
by running $\pi$ for $h$ steps in $M$ is the probability mass function on $\mathcal{X}$ given by
$x_0 \sim P_0$ and $x_{h+1} \sim P_{x_h, \pi(x_h)}$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2, where
$x_h \sim \pi$ is reached after $h - 1$ steps in the numbering $1, \dots, H$. -/
noncomputable def contextLaw (M : ContextualDecisionProcess X A level) (π : X → A) : ℕ → PMF X
  | 0 => M.init
  | h + 1 => (M.contextLaw π h).bind fun x => M.trans x (π x)

section Lemmas

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  (M : ContextualDecisionProcess X A level)

-- A probability mass function gives probability `1` to its support.
private theorem ae_mem_support (p : PMF X) :
    ∀ᵐ x ∂p.toMeasure, x ∈ p.support := by
  rw [← p.restrict_toMeasure_support]
  exact ae_restrict_mem p.support_countable.measurableSet

-- Every function on a countable space with measurable singletons that is bounded by `C` is
-- integrable for every finite measure.
private theorem integrable_of_abs_le [Countable X] {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hf x)

omit [MeasurableSpace X] in
-- The mean reward lies in `[0, 1]`.
theorem meanReward_mem_Icc (x : X) (a : A) : M.meanReward x a ∈ Set.Icc (0 : ℝ) 1 := by
  have hae := M.ae_reward_mem_Icc x a
  refine ⟨integral_nonneg_of_ae (hae.mono fun r hr => hr.1), ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := M.reward x a) (f := fun r : ℝ => r) (C := 1)
    (hae.mono fun r hr => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1], hr.2⟩)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

omit [MeasurableSpace X] in
-- The reward `r` is integrable under every reward law.
theorem integrable_reward (x : X) (a : A) : Integrable (fun r : ℝ => r) (M.reward x a) :=
  Integrable.of_bound measurable_id.aestronglyMeasurable 1
    ((M.ae_reward_mem_Icc x a).mono fun r hr => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1], hr.2⟩)

-- The optimal value with `k` steps to go lies in `[0, k]`.
theorem valueToGo_mem_Icc (k : ℕ) (x : X) : M.valueToGo k x ∈ Set.Icc (0 : ℝ) k := by
  induction k generalizing x with
  | zero => simp [valueToGo]
  | succ k ih =>
    have hterm : ∀ a, M.meanReward x a + ∫ x', M.valueToGo k x' ∂(M.trans x a).toMeasure ∈
        Set.Icc (0 : ℝ) (k + 1) := by
      intro a
      have hr := M.meanReward_mem_Icc x a
      have h0 : 0 ≤ ∫ x', M.valueToGo k x' ∂(M.trans x a).toMeasure :=
        integral_nonneg fun x' => (ih x').1
      have h1 := norm_integral_le_of_norm_le_const (μ := (M.trans x a).toMeasure)
        (f := M.valueToGo k) (C := k) (Filter.Eventually.of_forall fun x' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (ih x').1]
          exact (ih x').2)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
      have h2 := le_abs_self (∫ x', M.valueToGo k x' ∂(M.trans x a).toMeasure)
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simp only [valueToGo, Nat.cast_add, Nat.cast_one]
    exact ⟨Real.iSup_nonneg fun a => (hterm a).1,
      Real.iSup_le (fun a => (hterm a).2) (by positivity)⟩

-- The optimal action value with `k` steps to go lies in `[0, k]`.
theorem actionValueToGo_mem_Icc (k : ℕ) (x : X) (a : A) :
    M.actionValueToGo k x a ∈ Set.Icc (0 : ℝ) k := by
  cases k with
  | zero => simp [actionValueToGo]
  | succ k =>
    have hr := M.meanReward_mem_Icc x a
    have h0 : 0 ≤ ∫ x', M.valueToGo k x' ∂(M.trans x a).toMeasure :=
      integral_nonneg fun x' => (M.valueToGo_mem_Icc k x').1
    have h1 := norm_integral_le_of_norm_le_const (μ := (M.trans x a).toMeasure)
      (f := M.valueToGo k) (C := k) (Filter.Eventually.of_forall fun x' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (M.valueToGo_mem_Icc k x').1]
        exact (M.valueToGo_mem_Icc k x').2)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    have h2 := le_abs_self (∫ x', M.valueToGo k x' ∂(M.trans x a).toMeasure)
    simp only [actionValueToGo, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

-- `0 ≤ V_M ≤ H`.
theorem optValue_mem_Icc (x : X) : M.optValue x ∈ Set.Icc (0 : ℝ) H := by
  have h := M.valueToGo_mem_Icc (H - level x) x
  exact ⟨h.1, h.2.trans (by exact_mod_cast Nat.sub_le H _)⟩

-- `0 ≤ Q_M ≤ H`.
theorem optActionValue_mem_Icc (x : X) (a : A) : M.optActionValue x a ∈ Set.Icc (0 : ℝ) H := by
  have h := M.actionValueToGo_mem_Icc (H - level x) x a
  exact ⟨h.1, h.2.trans (by exact_mod_cast Nat.sub_le H _)⟩

-- Bellman optimality: `V_M(x) = sup_a Q_M(x, a)` at every context, the last level included.
theorem optValue_eq_iSup (x : X) : M.optValue x = ⨆ a, M.optActionValue x a := by
  unfold optValue optActionValue
  generalize H - (level x : ℕ) = k
  cases k with
  | zero => simp [valueToGo, actionValueToGo]
  | succ k => simp only [valueToGo, actionValueToGo]

-- Bellman equation: `Q_M(x, a) = E_{r ∼ R(x, a)} r + E_{x' ∼ P_{x,a}} V_M(x')` below the last
-- level.
theorem optActionValue_eq {x : X} (hx : (level x : ℕ) < H)
    (a : A) : M.optActionValue x a =
      M.meanReward x a + ∫ x', M.optValue x' ∂(M.trans x a).toMeasure := by
  obtain ⟨k, hk⟩ : ∃ k, H - (level x : ℕ) = k + 1 := ⟨H - level x - 1, by omega⟩
  have hint : ∫ x', M.valueToGo k x' ∂(M.trans x a).toMeasure =
      ∫ x', M.optValue x' ∂(M.trans x a).toMeasure := by
    refine integral_congr_ae ((ae_mem_support (M.trans x a)).mono fun x' hx' => ?_)
    have hlev := M.level_eq_succ_of_mem_support_trans x a x' hx hx'
    have hk' : H - (level x' : ℕ) = k := by omega
    simp only [optValue, hk']
  rw [optActionValue, hk, actionValueToGo]
  exact congrArg (M.meanReward x a + ·) hint

-- `Q_M = 0` on the last level.
theorem optActionValue_of_level_eq {x : X} (hx : (level x : ℕ) = H) (a : A) :
    M.optActionValue x a = 0 := by
  simp [optActionValue, hx, actionValueToGo]

-- A greedy policy attains the optimal value: `Q_M(x, π x) = V_M(x)`.
theorem IsOptimalPolicy.optActionValue_eq_optValue [Finite A] {π : X → A}
    (hπ : M.IsOptimalPolicy π) (x : X) : M.optActionValue x (π x) = M.optValue x := by
  have : Nonempty A := ⟨π x⟩
  rw [optValue_eq_iSup]
  exact le_antisymm (le_ciSup (Set.finite_range _).bddAbove (π x)) (ciSup_le (hπ x))

-- Every model with finitely many actions, at least one, has an optimal policy.
theorem exists_isOptimalPolicy [Finite A] [Nonempty A] : ∃ π : X → A, M.IsOptimalPolicy π := by
  choose π hπ using fun x => Finite.exists_max (M.optActionValue x)
  exact ⟨π, hπ⟩

omit [MeasurableSpace X] in
-- The context reached after `h ≤ H` steps lies on level `h`.
theorem level_eq_of_mem_support_contextLaw (π : X → A) {h : ℕ} (hh : h ≤ H) {x : X}
    (hx : x ∈ (M.contextLaw π h).support) : (level x : ℕ) = h := by
  induction h generalizing x with
  | zero => simpa using congrArg Fin.val (M.level_eq_zero_of_mem_support_init x hx)
  | succ h ih =>
    rw [contextLaw, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hly := ih (by omega) hy
    have := M.level_eq_succ_of_mem_support_trans y (π y) x (by omega) hxy
    omega

-- `E_{(r, x') ∼ M_{x,a}} (r + V(x')) = E_{r ∼ R(x, a)} r + E_{x' ∼ P_{x,a}} V(x')` for bounded `V`.
theorem integral_stepLaw_add [Countable X] (x : X) (a : A)
    {V : X → ℝ} {C : ℝ} (hV : ∀ x', |V x'| ≤ C) :
    ∫ z, (z.1 + V z.2) ∂M.stepLaw x a =
      M.meanReward x a + ∫ x', V x' ∂(M.trans x a).toMeasure := by
  unfold stepLaw
  rw [integral_add ((M.integrable_reward x a).comp_fst _)
      ((integrable_of_abs_le hV _).comp_snd _),
    integral_fun_fst (fun r : ℝ => r), integral_fun_snd V]
  simp [meanReward]

omit [MeasurableSingletonClass X] in
-- Under each step law the reward lies in `[0, 1]` almost surely.
theorem ae_stepLaw_fst_mem_Icc (x : X) (a : A) :
    ∀ᵐ z ∂M.stepLaw x a, z.1 ∈ Set.Icc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (M.ae_reward_mem_Icc x a)

end Lemmas

end ContextualDecisionProcess

section Witness

variable {X A : Type*} {H : ℕ} {level : X → Fin (H + 1)} [MeasurableSpace X]

open ContextualDecisionProcess

-- `misfitAt M⋆ M' π' f x`: the difference
-- `E_{(r, x') ∼ M'_{x,a}} f(x, a, r, x') - E_{(r, x') ∼ M⋆_{x,a}} f(x, a, r, x')` at the context
-- `x` under the action `a = π' x`, the expectations being Bochner integrals, `0` for a function
-- that is not integrable.
noncomputable def misfitAt (Mstar M' : ContextualDecisionProcess X A level) (π' : X → A)
    (f : X × A × ℝ × X → ℝ) (x : X) : ℝ :=
  (∫ z, f (x, π' x, z.1, z.2) ∂M'.stepLaw x (π' x)) -
    ∫ z, f (x, π' x, z.1, z.2) ∂Mstar.stepLaw x (π' x)

/-- **Witnessed model misfit in a contextual decision process.** Let $M^\star$ (the true model)
and $M'$ be models of a contextual decision process on contexts $\mathcal{X}$, whose singletons
are measurable, and actions
$\mathcal{A}$, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be deterministic policies, $h \in
\mathbb{N}$, and $\mathcal{F}$ a set of functions $\mathcal{X} \times \mathcal{A} \times
\mathbb{R} \times \mathcal{X} \to \mathbb{R}$. The model misfit of $M'$ witnessed by $\pi$ at step
$h$ is
$$
\mathcal{W} = \sup_{f \in \mathcal{F}} \mathbb{E}_{x_h \sim \pi} \Big[
\mathbb{E}_{(r, x') \sim M'_{x_h, a_h}} f(x_h, a_h, r, x') -
\mathbb{E}_{(r, x') \sim M^\star_{x_h, a_h}} f(x_h, a_h, r, x') \Big], \qquad a_h = \pi'(x_h),
$$
where $x_h$ is the context reached by running $\pi$ for $h$ steps in $M^\star$ from its initial
distribution, and $(r, x') \sim M_{x,a}$ draws $r \sim R(x, a)$ and $x' \sim P_{x,a}$
independently. The supremum is taken in $[-\infty, \infty]$, so it is $-\infty$ for empty
$\mathcal{F}$, and the expectations are Bochner integrals, $0$ for a function that is not
integrable. For models $M$ and $M'$ with optimal policies $\pi_M$ and $\pi_{M'}$, the misfit
$\mathcal{W}(M, M', h; \mathcal{F})$ is the value at $\pi = \pi_M$ and $\pi' = \pi_{M'}$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 3, Eq. (2), where
step $h$ is numbered $h + 1$. -/
noncomputable def witnessedMisfit [MeasurableSingletonClass X]
    (Mstar : ContextualDecisionProcess X A level) (π π' : X → A)
    (M' : ContextualDecisionProcess X A level) (h : ℕ) (𝓕 : Set (X × A × ℝ × X → ℝ)) : EReal :=
  ⨆ f ∈ 𝓕, ((∫ x, misfitAt Mstar M' π' f x ∂(Mstar.contextLaw π h).toMeasure : ℝ) : EReal)

-- The average over `x_h ∼ π` of the per-context suprema `sup_{f ∈ 𝓕} misfitAt M⋆ M' π' f x_h`,
-- each taken in `ℝ` (Mathlib's `⨆`, which is `0` for an empty `𝓕` and for a family unbounded
-- above).
noncomputable def avgPerContextMisfit [MeasurableSingletonClass X]
    (Mstar : ContextualDecisionProcess X A level) (π π' : X → A)
    (M' : ContextualDecisionProcess X A level) (h : ℕ)
    (𝓕 : Set (X × A × ℝ × X → ℝ)) : ℝ :=
  ∫ x, (⨆ f : 𝓕, misfitAt Mstar M' π' f x) ∂(Mstar.contextLaw π h).toMeasure

variable [MeasurableSingletonClass X]

/-- **Average Bellman error in a contextual decision process.** Let $M^\star$ (the true model)
and $M'$ be models of a contextual decision process on contexts $\mathcal{X}$, whose singletons
are measurable, and actions
$\mathcal{A}$, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be deterministic policies and $h \in
\mathbb{N}$. The average Bellman error of the optimal action value $Q_{M'}$ of $M'$ is
$$
\mathcal{E}_B = \mathbb{E}\big[ Q_{M'}(x_h, a_h) - r_h - Q_{M'}(x_{h+1}, a_{h+1}) \big],
$$
where $x_h$ is the context reached by running $\pi$ for $h$ steps in $M^\star$ from its initial
distribution, $a_h = \pi'(x_h)$, $(r_h, x_{h+1}) \sim M^\star_{x_h, a_h}$ draws
$r_h \sim R^\star(x_h, a_h)$ and $x_{h+1} \sim P^\star_{x_h, a_h}$ independently, and
$a_{h+1} = \pi'(x_{h+1})$. The expectations are Bochner integrals. For models $M$ and $M'$ with
optimal policies $\pi_M$ and $\pi_{M'}$, $\mathcal{E}_B(M, M', h)$ is the value at $\pi = \pi_M$
and $\pi' = \pi_{M'}$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Eq. (4), extended to models
through $Q_{M'}$, where step $h$ is numbered $h + 1$. -/
noncomputable def avgBellmanError (Mstar : ContextualDecisionProcess X A level) (π π' : X → A)
    (M' : ContextualDecisionProcess X A level) (h : ℕ) : ℝ :=
  ∫ x, (M'.optActionValue x (π' x) -
      ∫ z, (z.1 + M'.optActionValue z.2 (π' z.2)) ∂Mstar.stepLaw x (π' x))
    ∂(Mstar.contextLaw π h).toMeasure

/-- **Bellman domination for a class of models of a contextual decision process.** Let $M^\star$
(the true model) be a model of a contextual decision process with horizon $H$ on contexts
$\mathcal{X}$, whose singletons are measurable, and actions $\mathcal{A}$, let $\mathcal{M}$ be a
finite set of models, each model $M$ with a policy $\pi_M$, any deterministic policy given as an
argument (the source takes $\pi_M$ to be an optimal policy of $M$), and let $\mathcal{F}$ be a set
of functions
$f : \mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$. The
class $\mathcal{F}$ satisfies Bellman domination for $\mathcal{M}$ if $\mathcal{F}$ is symmetric
($f \in \mathcal{F} \Rightarrow -f \in \mathcal{F}$), finite, with $|f| \le 2$ everywhere for
every $f \in \mathcal{F}$, and
$$
\mathcal{E}_B(M, M', h) \le \mathcal{W}(M, M', h; \mathcal{F})
$$
for all $M, M' \in \mathcal{M}$ and every step $h < H$, with the average Bellman error and the
witnessed model misfit taken at $\pi = \pi_M$ and $\pi' = \pi_{M'}$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Assumption 2. -/
def IsBellmanDominated (Mstar : ContextualDecisionProcess X A level)
    (pol : ContextualDecisionProcess X A level → X → A)
    (𝓜 : Finset (ContextualDecisionProcess X A level)) (𝓕 : Set (X × A × ℝ × X → ℝ)) : Prop :=
  (∀ f ∈ 𝓕, -f ∈ 𝓕) ∧ 𝓕.Finite ∧ (∀ f ∈ 𝓕, ∀ z, |f z| ≤ 2) ∧
    ∀ h < H, ∀ M ∈ 𝓜, ∀ M' ∈ 𝓜, (avgBellmanError Mstar (pol M) (pol M') M' h : EReal) ≤
      witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕

-- The set `𝒩_{κ,h}` of real matrices indexed by `𝓜` with `κ 𝓔_B ≤ B ≤ 𝒲` entrywise.
def witnessMatrices (Mstar : ContextualDecisionProcess X A level)
    (pol : ContextualDecisionProcess X A level → X → A)
    (𝓜 : Finset (ContextualDecisionProcess X A level)) (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ : ℝ)
    (h : ℕ) : Set (Matrix 𝓜 𝓜 ℝ) :=
  {B | ∀ M M' : 𝓜, κ * avgBellmanError Mstar (pol M) (pol M') M' h ≤ B M M' ∧
    (B M M' : EReal) ≤ witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕}

/-- **Witness rank of a class of models of a contextual decision process.** Let $M^\star$ (the
true model) be a model of a contextual decision process on contexts $\mathcal{X}$, whose
singletons are measurable, and actions $\mathcal{A}$, let $\mathcal{M}$ be a finite set of
models, each model $M$ with a policy $\pi_M$, any deterministic policy given as an argument (the
source takes $\pi_M$ to be an optimal policy of $M$), let $\mathcal{F}$ be a set of functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$, and
$\kappa, \beta \in \mathbb{R}$, $h \in \mathbb{N}$. Let $\mathcal{N}_{\kappa,h}$ be the set of
real matrices $B$ with rows and columns indexed by $\mathcal{M}$ such that
$$
\kappa\, \mathcal{E}_B(M, M', h) \le B(M, M') \le \mathcal{W}(M, M', h; \mathcal{F})
\qquad \text{for all } M, M' \in \mathcal{M},
$$
with the average Bellman error and the witnessed model misfit taken at $\pi = \pi_M$ and
$\pi' = \pi_{M'}$. The witness rank is
$$
\mathrm{W}(\kappa, \beta, \mathcal{M}, \mathcal{F}, h) =
\inf_{B \in \mathcal{N}_{\kappa,h}} \operatorname{rank}(B, \beta)
\in \mathbb{N} \cup \{\infty\},
$$
the infimum in $\mathbb{N} \cup \{\infty\}$ of the factorization ranks with row-norm products
at most $\beta$ (`Matrix.boundedFactorizationRank`) of the matrices of
$\mathcal{N}_{\kappa,h}$, which is $\infty$ when $\mathcal{N}_{\kappa,h}$ is empty.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 5, which writes the
infimum as a minimum, for $\kappa \in (0, 1]$ and $h \in [H]$ numbered $h + 1$. -/
noncomputable def witnessRank (Mstar : ContextualDecisionProcess X A level)
    (pol : ContextualDecisionProcess X A level → X → A)
    (𝓜 : Finset (ContextualDecisionProcess X A level)) (𝓕 : Set (X × A × ℝ × X → ℝ))
    (κ β : ℝ) (h : ℕ) : ℕ∞ :=
  ⨅ B ∈ witnessMatrices Mstar pol 𝓜 𝓕 κ h, B.boundedFactorizationRank β

/-- **Witness rank of a class of models of a contextual decision process over all steps.** Let
$M^\star$ (the true model) be a model of a contextual decision process with horizon $H$ on
contexts whose singletons are measurable, let $\mathcal{M}$ be a finite set of models, each model
$M$ with a policy $\pi_M$, any deterministic policy given as an argument (the source takes
$\pi_M$ to be an optimal policy of $M$), let $\mathcal{F}$ be a set of test functions and
$\kappa, \beta \in \mathbb{R}$. The witness rank over all steps is
$$
\mathrm{W}_\kappa = \max_{h \in [H]} \mathrm{W}(\kappa, \beta, \mathcal{M}, \mathcal{F}, h),
$$
the supremum in $\mathbb{N} \cup \{\infty\}$ over the steps $h = 0, \dots, H - 1$ of the witness
rank, which is $0$ for $H = 0$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.3. -/
noncomputable def maxWitnessRank (Mstar : ContextualDecisionProcess X A level)
    (pol : ContextualDecisionProcess X A level → X → A)
    (𝓜 : Finset (ContextualDecisionProcess X A level)) (𝓕 : Set (X × A × ℝ × X → ℝ))
    (κ β : ℝ) : ℕ∞ :=
  ⨆ h : Fin H, witnessRank Mstar pol 𝓜 𝓕 κ β h

section WitnessLemmas

variable (Mstar M' : ContextualDecisionProcess X A level) (π π' : X → A) (h : ℕ)

omit [MeasurableSingletonClass X] in
-- `misfitAt` is odd in the test function.
theorem misfitAt_neg (f : X × A × ℝ × X → ℝ) (x : X) :
    misfitAt Mstar M' π' (-f) x = -misfitAt Mstar M' π' f x := by
  simp only [misfitAt, Pi.neg_apply, integral_neg]
  ring

omit [MeasurableSingletonClass X] in
-- A test function bounded by `C` has `|misfitAt f x| ≤ 2 C`.
theorem abs_misfitAt_le {f : X × A × ℝ × X → ℝ} {C : ℝ} (hf : ∀ z, |f z| ≤ C) (x : X) :
    |misfitAt Mstar M' π' f x| ≤ 2 * C := by
  have h1 : ∀ (μ : Measure (ℝ × X)) [IsProbabilityMeasure μ],
      |∫ z, f (x, π' x, z.1, z.2) ∂μ| ≤ C := by
    intro μ _
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => f (x, π' x, z.1, z.2))
      (C := C) (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hf _)
    simpa [Real.norm_eq_abs] using this
  calc |misfitAt Mstar M' π' f x|
      ≤ |∫ z, f (x, π' x, z.1, z.2) ∂M'.stepLaw x (π' x)| +
          |∫ z, f (x, π' x, z.1, z.2) ∂Mstar.stepLaw x (π' x)| := abs_sub _ _
    _ ≤ C + C := add_le_add (h1 _) (h1 _)
    _ = 2 * C := by ring

omit [MeasurableSingletonClass X] in
-- The value `E_{x_h ∼ π} misfitAt f x_h` of a test function bounded by `C` is at most `2 C` in
-- absolute value.
theorem abs_integral_misfitAt_le {f : X × A × ℝ × X → ℝ} {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    |∫ x, misfitAt Mstar M' π' f x ∂(Mstar.contextLaw π h).toMeasure| ≤ 2 * C := by
  have := norm_integral_le_of_norm_le_const (μ := (Mstar.contextLaw π h).toMeasure)
    (f := misfitAt Mstar M' π' f) (C := 2 * C) (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using abs_misfitAt_le Mstar M' π' hf x)
  simpa [Real.norm_eq_abs] using this

-- For test functions bounded by `C`, the witnessed misfit is at most `2 C`.
theorem witnessedMisfit_le {𝓕 : Set (X × A × ℝ × X → ℝ)} {C : ℝ}
    (hC : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ C) :
    witnessedMisfit Mstar π π' M' h 𝓕 ≤ ((2 * C : ℝ) : EReal) :=
  iSup₂_le fun f hf => EReal.coe_le_coe_iff.mpr
    ((le_abs_self _).trans (abs_integral_misfitAt_le Mstar M' π π' h (hC f hf)))

-- For a nonempty symmetric class, the witnessed misfit is nonnegative.
theorem witnessedMisfit_nonneg {𝓕 : Set (X × A × ℝ × X → ℝ)} (hsymm : ∀ f ∈ 𝓕, -f ∈ 𝓕)
    (hne : 𝓕.Nonempty) : 0 ≤ witnessedMisfit Mstar π π' M' h 𝓕 := by
  obtain ⟨f, hf⟩ := hne
  have hneg : ∫ x, misfitAt Mstar M' π' (-f) x ∂(Mstar.contextLaw π h).toMeasure =
      -∫ x, misfitAt Mstar M' π' f x ∂(Mstar.contextLaw π h).toMeasure := by
    simp only [misfitAt_neg, integral_neg]
  rcases le_total 0 (∫ x, misfitAt Mstar M' π' f x ∂(Mstar.contextLaw π h).toMeasure)
    with hpos | hnonpos
  · exact le_iSup₂_of_le f hf (EReal.coe_nonneg.mpr hpos)
  · refine le_iSup₂_of_le (-f) (hsymm f hf) (EReal.coe_nonneg.mpr ?_)
    rw [hneg]
    exact neg_nonneg.mpr hnonpos

/-- **Witnessed model misfit for all test functions bounded by one.** Let $M^\star$ (the true
model) and $M'$ be models of a contextual decision process on a countable set of contexts
$\mathcal{X}$ with measurable singletons and a countable set of actions $\mathcal{A}$ with
measurable singletons, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$
be deterministic policies and $h \in \mathbb{N}$. For the class $\mathcal{F}$ of all measurable
functions $f : \mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to
\mathbb{R}$ with $|f| \le 1$, the witnessed model misfit and the average over $x_h \sim \pi$ of
the per-context suprema
$\sup_{f \in \mathcal{F}} \big(\mathbb{E}_{M'_{x_h, a_h}} f - \mathbb{E}_{M^\star_{x_h, a_h}}
f\big)$ coincide, and both equal
$$
\mathbb{E}_{x_h \sim \pi} \big\lVert R'_{x_h, a_h} \circ P'_{x_h, a_h} - R^\star_{x_h, a_h}
\circ P^\star_{x_h, a_h} \big\rVert_{\mathrm{TV}}, \qquad a_h = \pi'(x_h),
$$
where $R_{x,a} \circ P_{x,a}$ is the law of $(r, x')$ with $r \sim R(x, a)$ and
$x' \sim P_{x,a}$ independent, and
$\lVert P_1 - P_2 \rVert_{\mathrm{TV}} = 2 \sup_B |P_1(B) - P_2(B)|$ over measurable sets
$B \subseteq \mathbb{R} \times \mathcal{X}$. Moreover a single $f \in \mathcal{F}$ attains the
per-context bound at every context $x$ at once:
$$
\mathbb{E}_{M'_{x, a}} f - \mathbb{E}_{M^\star_{x, a}} f = \big\lVert R'_{x, a} \circ P'_{x, a} -
R^\star_{x, a} \circ P^\star_{x, a} \big\rVert_{\mathrm{TV}}, \qquad a = \pi'(x).
$$

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Eq. (3), which states that
$\mathcal{W}$ is the average total variation, and footnote 7, which writes the total variation of
discrete laws as $\sum_x |P_1(x) - P_2(x)|$; the equality with the average of the per-context
suprema and the form $2 \sup_B |P_1(B) - P_2(B)|$ are derived here. -/
theorem witnessedMisfit_eq_integral_totalVariationDist [Countable X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] :
    witnessedMisfit Mstar π π' M' h {f | Measurable f ∧ ∀ z, |f z| ≤ 1} =
        ((∫ x, 2 * MathlibExt.Probability.TotalVariationDistance.totalVariationDist
          (M'.stepLaw x (π' x)) (Mstar.stepLaw x (π' x)) ∂(Mstar.contextLaw π h).toMeasure :
          ℝ) : EReal) ∧
      avgPerContextMisfit Mstar π π' M' h {f | Measurable f ∧ ∀ z, |f z| ≤ 1} =
        ∫ x, 2 * MathlibExt.Probability.TotalVariationDistance.totalVariationDist
          (M'.stepLaw x (π' x)) (Mstar.stepLaw x (π' x)) ∂(Mstar.contextLaw π h).toMeasure ∧
      ∃ f ∈ {f | Measurable f ∧ ∀ z, |f z| ≤ 1}, ∀ x, misfitAt Mstar M' π' f x =
        2 * MathlibExt.Probability.TotalVariationDistance.totalVariationDist
          (M'.stepLaw x (π' x)) (Mstar.stepLaw x (π' x)) := by
  open MathlibExt.Probability.TotalVariationDistance in
  set 𝓕 : Set (X × A × ℝ × X → ℝ) := {f | Measurable f ∧ ∀ z, |f z| ≤ 1} with h𝓕
  set T : X → ℝ := fun x =>
    2 * totalVariationDist (M'.stepLaw x (π' x)) (Mstar.stepLaw x (π' x)) with hT
  have hle : ∀ f ∈ 𝓕, ∀ x, misfitAt Mstar M' π' f x ≤ T x := by
    intro f hf x
    have hmeas : Measurable fun z : ℝ × X => f (x, π' x, z.1, z.2) :=
      hf.1.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd)))
    exact integral_sub_integral_le_two_mul_totalVariationDist hmeas fun z => hf.2 _
  -- The test function `1 - 2 · 1_{s(x, a)}(r, x')`, with a Hahn set `s(x, a)` chosen separately
  -- at each pair `(x, a)`, attains the bound at every context; it is measurable as the contexts
  -- and the actions are countable.
  choose s hs using fun x a => exists_isHahnDecomposition (M'.stepLaw x a) (Mstar.stepLaw x a)
  set fstar : X × A × ℝ × X → ℝ := fun p => 1 - 2 * (s p.1 p.2.1).indicator 1 p.2.2
    with hfstar
  have hfstar_mem : fstar ∈ 𝓕 := by
    refine ⟨?_, fun p => ?_⟩
    · refine measurable_from_prod_countable_right fun x => ?_
      refine measurable_from_prod_countable_right fun a => ?_
      exact measurable_const.sub
        (measurable_const.mul (measurable_const.indicator (hs x a).measurableSet))
    · by_cases hp : p.2.2 ∈ s p.1 p.2.1 <;> norm_num [hfstar, hp]
  have heq : ∀ x, misfitAt Mstar M' π' fstar x = T x := fun x =>
    integral_sub_integral_eq_two_mul_totalVariationDist (hs x (π' x))
  have hTbd : ∀ x, |T x| ≤ 2 := fun x => by
    have h0 := totalVariationDist_nonneg (μ := M'.stepLaw x (π' x))
      (ν := Mstar.stepLaw x (π' x))
    have h1 := totalVariationDist_le_one (μ := M'.stepLaw x (π' x))
      (ν := Mstar.stepLaw x (π' x))
    rw [hT, abs_of_nonneg (by positivity)]
    linarith
  have hTint : Integrable T (Mstar.contextLaw π h).toMeasure := integrable_of_abs_le hTbd _
  have hmisint : ∀ f ∈ 𝓕, Integrable (misfitAt Mstar M' π' f)
      (Mstar.contextLaw π h).toMeasure := fun f hf =>
    integrable_of_abs_le (abs_misfitAt_le Mstar M' π' hf.2) _
  refine ⟨le_antisymm ?_ ?_, ?_, ⟨fstar, hfstar_mem, heq⟩⟩
  · exact iSup₂_le fun f hf =>
      EReal.coe_le_coe_iff.mpr (integral_mono (hmisint f hf) hTint (hle f hf))
  · refine le_iSup₂_of_le fstar hfstar_mem (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
    exact (integral_congr_ae (Filter.Eventually.of_forall heq)).symm
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : Nonempty 𝓕 := ⟨⟨fstar, hfstar_mem⟩⟩
    refine le_antisymm (ciSup_le fun f => hle f f.2 x) ?_
    refine le_ciSup_of_le ⟨T x, ?_⟩ ⟨fstar, hfstar_mem⟩ (heq x).ge
    rintro _ ⟨f, rfl⟩
    exact hle f f.2 x

-- The kernel `(x, a) ↦ R(x, a) ∘ P_{x,a}` of a model with countably many contexts and actions,
-- whose singletons are measurable.
noncomputable def stepKernel [Countable X] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] (M : ContextualDecisionProcess X A level) :
    ProbabilityTheory.Kernel (X × A) (ℝ × X) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun p => M.stepLaw p.1 p.2

instance [Countable X] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (M : ContextualDecisionProcess X A level) : ProbabilityTheory.IsMarkovKernel (stepKernel M) :=
  ⟨fun p => (inferInstance : IsProbabilityMeasure (M.stepLaw p.1 p.2))⟩

-- The joint law of `((x_h, a_h), (r, x'))` when `x_h ∼ π` in `M⋆`, `a_h = π' x_h` and
-- `(r, x') ∼ M_{x_h, a_h}`: the law of `(x_h, a_h)` composed with the kernel of `M`.
noncomputable def jointLaw [Countable X] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] (Mstar : ContextualDecisionProcess X A level)
    (π π' : X → A) (M : ContextualDecisionProcess X A level) (h : ℕ) :
    Measure ((X × A) × (ℝ × X)) :=
  ((Mstar.contextLaw π h).map fun x => (x, π' x)).toMeasure.compProd (stepKernel M)

instance [Countable X] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (M : ContextualDecisionProcess X A level) : IsProbabilityMeasure (jointLaw Mstar π π' M h) := by
  unfold jointLaw
  infer_instance

/-- **Witnessed model misfit as a one-sided discrepancy between two joint laws.** Let
$M^\star$ (the true model) and $M'$ be models of a contextual decision process on a countable set
of contexts $\mathcal{X}$ with measurable singletons and a countable set of actions
$\mathcal{A}$ with measurable singletons, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be
deterministic policies and $h \in \mathbb{N}$. Let $J'$ and $J^\star$ be the joint laws of
$((x_h, a_h), (r, x'))$ where $x_h$ is the context reached by running $\pi$ for $h$ steps in
$M^\star$, $a_h = \pi'(x_h)$, and $(r, x')$ is drawn from $M'_{x_h, a_h}$, respectively
$M^\star_{x_h, a_h}$ (the law of $(x_h, a_h)$ composed with the kernel
$(x, a) \mapsto R(x, a) \circ P_{x,a}$ of the model). Both have the law of $(x_h, a_h)$ as their
first marginal, and for every set $\mathcal{F}$ of measurable functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$, each
bounded, the witnessed model misfit is
$$
\mathcal{W} = \sup_{f \in \mathcal{F}} \big( \mathbb{E}_{J'} f - \mathbb{E}_{J^\star} f \big),
$$
the supremum of the signed differences, a one-sided discrepancy between $J'$ and $J^\star$, taken
in $[-\infty, \infty]$. When $\mathcal{F}$ is symmetric ($f \in \mathcal{F} \Rightarrow
-f \in \mathcal{F}$), it is also
$\sup_{f \in \mathcal{F}} |\mathbb{E}_{J'} f - \mathbb{E}_{J^\star} f|$, for nonempty
$\mathcal{F}$ the integral probability metric between $J'$ and $J^\star$ defined by
$\mathcal{F}$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 4: the integral
probability metrics of symmetric classes and the paragraph after Definition 3. -/
theorem witnessedMisfit_eq_iSup_jointLaw [Countable X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A]
    {𝓕 : Set (X × A × ℝ × X → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ ∃ C, ∀ z, |f z| ≤ C) :
    (jointLaw Mstar π π' M' h).fst =
        ((Mstar.contextLaw π h).map fun x => (x, π' x)).toMeasure ∧
      (jointLaw Mstar π π' Mstar h).fst =
        ((Mstar.contextLaw π h).map fun x => (x, π' x)).toMeasure ∧
      witnessedMisfit Mstar π π' M' h 𝓕 = ⨆ f ∈ 𝓕,
        ((∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' M' h -
          ∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' Mstar h : ℝ) : EReal) ∧
      ((∀ f ∈ 𝓕, -f ∈ 𝓕) → witnessedMisfit Mstar π π' M' h 𝓕 = ⨆ f ∈ 𝓕,
        ((|∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' M' h -
          ∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' Mstar h| : ℝ) : EReal)) := by
  have hsigned : witnessedMisfit Mstar π π' M' h 𝓕 = ⨆ f ∈ 𝓕,
      ((∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' M' h -
        ∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' Mstar h : ℝ) : EReal) := by
    refine iSup_congr fun f => iSup_congr fun hf => ?_
    obtain ⟨hmeas, C, hC⟩ := h𝓕 f hf
    have hinner : ∀ M : ContextualDecisionProcess X A level, ∀ x,
        |∫ z, f (x, π' x, z.1, z.2) ∂M.stepLaw x (π' x)| ≤ C := fun M x => by
      have := norm_integral_le_of_norm_le_const (μ := M.stepLaw x (π' x))
        (f := fun z => f (x, π' x, z.1, z.2)) (C := C)
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC _)
      simpa [Real.norm_eq_abs] using this
    have key : ∀ M : ContextualDecisionProcess X A level,
        ∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' M h =
          ∫ x, ∫ z, f (x, π' x, z.1, z.2) ∂M.stepLaw x (π' x)
            ∂(Mstar.contextLaw π h).toMeasure := by
      intro M
      have hgm : Measurable fun p : (X × A) × (ℝ × X) => f (p.1.1, p.1.2, p.2.1, p.2.2) :=
        hmeas.comp (by fun_prop)
      have hint : Integrable (fun p : (X × A) × (ℝ × X) => f (p.1.1, p.1.2, p.2.1, p.2.2))
          (jointLaw Mstar π π' M h) :=
        Integrable.of_bound hgm.aestronglyMeasurable C
          (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC _)
      rw [jointLaw, Measure.integral_compProd hint,
        ← PMF.toMeasure_map (fun x : X => (x, π' x)) _ Measurable.of_discrete,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rfl
    rw [key, key, ← integral_sub (integrable_of_abs_le (hinner M') _)
      (integrable_of_abs_le (hinner Mstar) _)]
    rfl
  refine ⟨Measure.fst_compProd _ _, Measure.fst_compProd _ _, hsigned, fun hsymm => ?_⟩
  -- For a symmetric class, the signed difference of `-f` is minus that of `f`.
  have hneg : ∀ f : X × A × ℝ × X → ℝ,
      (∫ p, (-f) (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' M' h -
        ∫ p, (-f) (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' Mstar h) =
      -(∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' M' h -
        ∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' Mstar h) := fun f => by
    simp only [Pi.neg_apply, integral_neg]
    ring
  rw [hsigned]
  refine le_antisymm (iSup₂_mono fun f _ => EReal.coe_le_coe_iff.mpr (le_abs_self _)) ?_
  refine iSup₂_le fun f hf => ?_
  rcases le_total 0 (∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' M' h -
      ∫ p, f (p.1.1, p.1.2, p.2.1, p.2.2) ∂jointLaw Mstar π π' Mstar h) with h0 | h0
  · rw [abs_of_nonneg h0]
    exact le_iSup₂_of_le f hf le_rfl
  · rw [abs_of_nonpos h0, ← hneg]
    exact le_iSup₂_of_le (-f) (hsymm f hf) le_rfl

/-- **Witnessed model misfit is at most the average of per-context suprema.** Let $M^\star$ (the
true model) and $M'$ be models of a contextual decision process on a countable set of contexts
$\mathcal{X}$ with measurable singletons and actions $\mathcal{A}$, let
$\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be deterministic policies, $h \in \mathbb{N}$, and let
$\mathcal{F}$ be a set of functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$, all bounded
in absolute value by one constant $C$. Then
$$
\mathcal{W} \le \mathbb{E}_{x_h \sim \pi} \Big[ \sup_{f \in \mathcal{F}} \big(
\mathbb{E}_{M'_{x_h, a_h}} f(x_h, a_h, r, x') - \mathbb{E}_{M^\star_{x_h, a_h}}
f(x_h, a_h, r, x') \big) \Big], \qquad a_h = \pi'(x_h),
$$
where $\mathcal{W}$ is the witnessed model misfit, one test function for all contexts, and each
supremum on the right is taken in $\mathbb{R}$, so it is $0$ for empty $\mathcal{F}$.

Source: derived here, for the witnessed model misfit of W. Sun, N. Jiang, A. Krishnamurthy,
A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and
Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933;
arXiv:1811.08540v3, Definition 3, which takes one test function for all contexts. -/
theorem witnessedMisfit_le_avgPerContextMisfit [Countable X]
    {𝓕 : Set (X × A × ℝ × X → ℝ)} {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ C) :
    witnessedMisfit Mstar π π' M' h 𝓕 ≤ (avgPerContextMisfit Mstar π π' M' h 𝓕 : EReal) := by
  have hbd : ∀ f ∈ 𝓕, ∀ x, |misfitAt Mstar M' π' f x| ≤ 2 * |C| := fun f hf x =>
    abs_misfitAt_le Mstar M' π' (fun z => (hC f hf z).trans (le_abs_self C)) x
  have hbdd : ∀ x, BddAbove (Set.range fun f : 𝓕 => misfitAt Mstar M' π' f x) := by
    intro x
    refine ⟨2 * |C|, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact (abs_le.mp (hbd g g.2 x)).2
  have hsupbd : ∀ x, |⨆ f : 𝓕, misfitAt Mstar M' π' f x| ≤ 2 * |C| := by
    intro x
    rcases isEmpty_or_nonempty 𝓕 with h𝓕 | h𝓕
    · rw [Real.iSup_of_isEmpty, abs_zero]
      positivity
    · rw [abs_le]
      obtain ⟨f⟩ := id h𝓕
      exact ⟨(abs_le.mp (hbd f f.2 x)).1.trans (le_ciSup (hbdd x) f),
        ciSup_le fun g => (abs_le.mp (hbd g g.2 x)).2⟩
  refine iSup₂_le fun f hf => EReal.coe_le_coe_iff.mpr ?_
  exact integral_mono (integrable_of_abs_le (hbd f hf) _) (integrable_of_abs_le hsupbd _)
    fun x => le_ciSup (hbdd x) (⟨f, hf⟩ : 𝓕)

omit [MeasurableSingletonClass X] in
-- The misfit of a model against itself vanishes.
theorem misfitAt_self (M : ContextualDecisionProcess X A level) (f : X × A × ℝ × X → ℝ)
    (x : X) : misfitAt M M π' f x = 0 :=
  sub_self _

-- For a nonempty class, the misfit of the true model witnessed by any policy is `0`.
theorem witnessedMisfit_self {𝓕 : Set (X × A × ℝ × X → ℝ)} (hne : 𝓕.Nonempty) :
    witnessedMisfit Mstar π π' Mstar h 𝓕 = 0 := by
  obtain ⟨f₀, hf₀⟩ := hne
  have hzero : ∀ f, ((∫ x, misfitAt Mstar Mstar π' f x ∂(Mstar.contextLaw π h).toMeasure :
      ℝ) : EReal) = 0 := fun f => by simp [misfitAt_self]
  refine le_antisymm (iSup₂_le fun f _ => (hzero f).le) ?_
  exact le_iSup₂_of_le f₀ hf₀ (hzero f₀).ge

-- For a model `M'` with an optimal policy `π'`, the average Bellman error at a step `h < H` is
-- the misfit witnessed by any test function `f` with `f(x, a, r, x') = r + V_{M'}(x')` for
-- rewards `r ∈ [0, 1]`.
theorem avgBellmanError_eq_integral_misfitAt [Countable X]
    [Finite A] (hπ' : M'.IsOptimalPolicy π') (hh : h < H) {f : X × A × ℝ × X → ℝ}
    (hf : ∀ x a r x', r ∈ Set.Icc (0 : ℝ) 1 → f (x, a, r, x') = r + M'.optValue x') :
    avgBellmanError Mstar π π' M' h =
      ∫ x, misfitAt Mstar M' π' f x ∂(Mstar.contextLaw π h).toMeasure := by
  have hV : ∀ x', |M'.optValue x'| ≤ H := fun x' => by
    rw [abs_of_nonneg (M'.optValue_mem_Icc x').1]
    exact (M'.optValue_mem_Icc x').2
  refine integral_congr_ae ((ae_mem_support _).mono fun x hx => ?_)
  have hlev := Mstar.level_eq_of_mem_support_contextLaw π hh.le hx
  have hfz : ∀ M : ContextualDecisionProcess X A level,
      ∫ z, f (x, π' x, z.1, z.2) ∂M.stepLaw x (π' x) =
        ∫ z, (z.1 + M'.optValue z.2) ∂M.stepLaw x (π' x) := fun M =>
    integral_congr_ae ((M.ae_stepLaw_fst_mem_Icc x (π' x)).mono fun z hz => hf _ _ _ _ hz)
  simp only [misfitAt, hfz, hπ'.optActionValue_eq_optValue]
  rw [M'.integral_stepLaw_add x (π' x) hV, ← M'.optActionValue_eq (by omega) (π' x),
    hπ'.optActionValue_eq_optValue]

-- For an optimal policy `π'` of the true model, its average Bellman error at a step `h < H` is
-- `0`.
theorem avgBellmanError_self [Countable X] [Finite A]
    (hπ' : Mstar.IsOptimalPolicy π') (hh : h < H) : avgBellmanError Mstar π π' Mstar h = 0 := by
  rw [avgBellmanError_eq_integral_misfitAt Mstar Mstar π π' h hπ' hh
    (f := fun p => p.2.2.1 + Mstar.optValue p.2.2.2) fun _ _ _ _ _ => rfl]
  simp [misfitAt_self]

/-- **Average Bellman error dominated through the value test function.** Let $M^\star$ (the true
model) and $M'$ be models of a contextual decision process with horizon $H$ on a countable set of
contexts $\mathcal{X}$ with measurable singletons and a finite set of actions $\mathcal{A}$, let
$\pi : \mathcal{X} \to \mathcal{A}$ be a deterministic policy and $\pi'$ an optimal policy of
$M'$, and let $h < H$. If the set $\mathcal{F}$ of test
functions contains a function $f$ with $f(x, a, r, x') = r + V_{M'}(x')$ for all contexts
$x, x'$, actions $a$ and rewards $r \in [0, 1]$ (for instance
$(x, a, r, x') \mapsto r + V_{M'}(x')$ itself), then
$$
\mathcal{E}_B \le \mathcal{W}
$$
for the average Bellman error and the witnessed model misfit of $M'$ at $\pi$, $\pi'$ and $h$.
Indeed $\mathcal{E}_B$ is the misfit witnessed by $f$ alone, by the Bellman equations of $M'$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 4, the paragraphs after
Eq. (4) and after Assumption 2. -/
theorem avgBellmanError_le_witnessedMisfit [Countable X] [Finite A]
    (hπ' : M'.IsOptimalPolicy π') (hh : h < H) {𝓕 : Set (X × A × ℝ × X → ℝ)}
    {f : X × A × ℝ × X → ℝ} (hf𝓕 : f ∈ 𝓕)
    (hf : ∀ x a r x', r ∈ Set.Icc (0 : ℝ) 1 → f (x, a, r, x') = r + M'.optValue x') :
    (avgBellmanError Mstar π π' M' h : EReal) ≤ witnessedMisfit Mstar π π' M' h 𝓕 := by
  rw [avgBellmanError_eq_integral_misfitAt Mstar M' π π' h hπ' hh hf]
  exact le_iSup₂_of_le f hf𝓕 le_rfl

end WitnessLemmas

/-- **Bellman domination from the value test functions.** Let $M^\star$ (the true model) be a
model of a contextual decision process with horizon $H$ on a countable set of contexts
$\mathcal{X}$ with measurable singletons and a finite set of actions $\mathcal{A}$, and let
$\mathcal{M}$ be a finite set of models in which each model $M$ uses an optimal policy $\pi_M$
of $M$. Let $\mathcal{F}$ be a symmetric finite set of functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$ with
$|f| \le 2$ for every $f \in \mathcal{F}$. If, for every $M \in \mathcal{M}$, $\mathcal{F}$
contains a function equal to $r + V_M(x')$ at every $(x, a, r, x')$ with reward $r \in [0, 1]$,
then $\mathcal{F}$ satisfies Bellman domination for $\mathcal{M}$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 4, the paragraph after
Assumption 2 and footnote 9. -/
theorem isBellmanDominated_of_forall_mem [Countable X] [Finite A]
    {Mstar : ContextualDecisionProcess X A level}
    {pol : ContextualDecisionProcess X A level → X → A}
    {𝓜 : Finset (ContextualDecisionProcess X A level)} {𝓕 : Set (X × A × ℝ × X → ℝ)}
    (hsymm : ∀ f ∈ 𝓕, -f ∈ 𝓕) (hfin : 𝓕.Finite) (hbdd : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 2)
    (hpol : ∀ M ∈ 𝓜, M.IsOptimalPolicy (pol M))
    (hmem : ∀ M ∈ 𝓜, ∃ f ∈ 𝓕, ∀ x a r x', r ∈ Set.Icc (0 : ℝ) 1 →
      f (x, a, r, x') = r + M.optValue x') :
    IsBellmanDominated Mstar pol 𝓜 𝓕 := by
  refine ⟨hsymm, hfin, hbdd, fun h hh M _ M' hM' => ?_⟩
  obtain ⟨f, hf𝓕, hf⟩ := hmem M' hM'
  exact avgBellmanError_le_witnessedMisfit Mstar M' (pol M) (pol M') h (hpol M' hM') hh hf𝓕 hf

-- Every matrix of `𝒩_{κ,h}` bounds the witness rank by its own rank.
theorem witnessRank_le_of_mem {Mstar : ContextualDecisionProcess X A level}
    {pol : ContextualDecisionProcess X A level → X → A}
    {𝓜 : Finset (ContextualDecisionProcess X A level)} {𝓕 : Set (X × A × ℝ × X → ℝ)}
    {κ : ℝ} {h : ℕ} {B : Matrix 𝓜 𝓜 ℝ} (hB : B ∈ witnessMatrices Mstar pol 𝓜 𝓕 κ h) (β : ℝ) :
    witnessRank Mstar pol 𝓜 𝓕 κ β h ≤ B.boundedFactorizationRank β :=
  iInf₂_le B hB

-- When `𝒩_{κ,h}` is nonempty, the minimum defining the witness rank is attained.
theorem exists_witnessRank_eq {Mstar : ContextualDecisionProcess X A level}
    {pol : ContextualDecisionProcess X A level → X → A}
    {𝓜 : Finset (ContextualDecisionProcess X A level)} {𝓕 : Set (X × A × ℝ × X → ℝ)}
    {κ : ℝ} {h : ℕ} (hne : (witnessMatrices Mstar pol 𝓜 𝓕 κ h).Nonempty) (β : ℝ) :
    ∃ B ∈ witnessMatrices Mstar pol 𝓜 𝓕 κ h,
      B.boundedFactorizationRank β = witnessRank Mstar pol 𝓜 𝓕 κ β h := by
  obtain ⟨B, hB, hBeq⟩ :=
    csInf_mem (hne.image fun B : Matrix 𝓜 𝓜 ℝ => B.boundedFactorizationRank β)
  exact ⟨B, hB, hBeq.trans (by rw [witnessRank, sInf_image])⟩

/-- **Under Bellman domination the witness rank is a minimum over a nonempty set.** Let
$M^\star$ (the true model) be a model of a contextual decision process with horizon $H$ on
contexts whose singletons are measurable, let $\mathcal{M}$ be a finite set of models, each model
$M$ with a policy $\pi_M$, and let the set
$\mathcal{F}$ of test functions satisfy Bellman domination for $\mathcal{M}$. Let $h < H$,
$\kappa \in [0, 1]$ and $\beta \in \mathbb{R}$. Then every witnessed model misfit
$\mathcal{W}(M, M', h; \mathcal{F})$, $M, M' \in \mathcal{M}$, is a real number, the real matrix
$\mathcal{W}$ of these misfits lies in $\mathcal{N}_{\kappa,h}$ (as $\mathcal{W} \ge 0$ and
$\mathcal{W} \ge \mathcal{E}_B$), and some matrix $B \in \mathcal{N}_{\kappa,h}$ attains the
witness rank: $\operatorname{rank}(B, \beta) = \mathrm{W}(\kappa, \beta, \mathcal{M},
\mathcal{F}, h)$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Assumption 2 and Definition 5;
derived here. -/
theorem IsBellmanDominated.witnessedMisfit_mem_witnessMatrices
    {Mstar : ContextualDecisionProcess X A level}
    {pol : ContextualDecisionProcess X A level → X → A}
    {𝓜 : Finset (ContextualDecisionProcess X A level)} {𝓕 : Set (X × A × ℝ × X → ℝ)}
    (hdom : IsBellmanDominated Mstar pol 𝓜 𝓕) {h : ℕ} (hh : h < H) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (β : ℝ) :
    (∀ M M' : 𝓜, witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕 ≠ ⊥ ∧
        witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕 ≠ ⊤) ∧
      (fun M M' : 𝓜 => (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal) ∈
        witnessMatrices Mstar pol 𝓜 𝓕 κ h ∧
      ∃ B ∈ witnessMatrices Mstar pol 𝓜 𝓕 κ h,
        B.boundedFactorizationRank β = witnessRank Mstar pol 𝓜 𝓕 κ β h := by
  obtain ⟨hsymm, -, hbdd, hdom⟩ := hdom
  have hfin : ∀ M M' : 𝓜, witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕 ≠ ⊥ ∧
      witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕 ≠ ⊤ := by
    intro M M'
    have hle := hdom h hh M M.2 M' M'.2
    refine ⟨fun hbot => ?_, fun htop => ?_⟩
    · rw [hbot] at hle
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    · have hup := witnessedMisfit_le Mstar M' (pol M) (pol M') h hbdd
      rw [htop] at hup
      exact EReal.coe_ne_top _ (top_le_iff.mp hup)
  have hmem : (fun M M' : 𝓜 => (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal) ∈
      witnessMatrices Mstar pol 𝓜 𝓕 κ h := by
    intro M M'
    obtain ⟨hb, ht⟩ := hfin M M'
    have hcoe := EReal.coe_toReal ht hb
    refine ⟨?_, hcoe.le⟩
    have hE : avgBellmanError Mstar (pol M) (pol M') M' h ≤
        (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal := by
      have := hdom h hh M M.2 M' M'.2
      rw [← hcoe] at this
      exact EReal.coe_le_coe_iff.mp this
    have hne : 𝓕.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hb
      simp [witnessedMisfit, hemp]
    have h0 : 0 ≤ (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal :=
      EReal.toReal_nonneg (witnessedMisfit_nonneg Mstar M' (pol M) (pol M') h hsymm hne)
    rcases le_total 0 (avgBellmanError Mstar (pol M) (pol M') M' h) with hpos | hneg
    · nlinarith
    · nlinarith
  exact ⟨hfin, hmem, exists_witnessRank_eq ⟨_, hmem⟩ β⟩

section PerContextExample

-- The example below: contexts `0, 1` on the first level and `2, 3` on the second, horizon `1`.
private def perContextLevel : Fin 4 → Fin (1 + 1) := fun i => if (i : ℕ) < 2 then 0 else 1

-- The uniform initial distribution on the contexts `0` and `1`.
private noncomputable def perContextInit : PMF (Fin 4) :=
  PMF.ofFintype ![2⁻¹, 2⁻¹, 0, 0] (by simp [Fin.sum_univ_four, ENNReal.inv_two_add_inv_two])

-- A model with one action, zero rewards and deterministic transitions `x ↦ next x`.
private noncomputable def perContextModel (next : Fin 4 → Fin 4)
    (hnext : ∀ i : Fin 4, (i : ℕ) < 2 → 2 ≤ (next i : ℕ)) :
    ContextualDecisionProcess (Fin 4) Unit perContextLevel where
  init := perContextInit
  trans x _ := PMF.pure (next x)
  reward _ _ := Measure.dirac 0
  isProbabilityMeasure_reward _ _ := inferInstance
  ae_reward_mem_Icc _ _ := (ae_dirac_iff measurableSet_Icc).mpr ⟨le_rfl, zero_le_one⟩
  level_eq_zero_of_mem_support_init x hx := by
    simp only [perContextInit, PMF.support_ofFintype, Function.mem_support] at hx
    fin_cases x <;> simp_all [perContextLevel]
  level_eq_succ_of_mem_support_trans x a x' hx hx' := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx'
    subst hx'
    have hx2 : (x : ℕ) < 2 := by
      by_contra hx2
      simp [perContextLevel, hx2] at hx
    have := hnext x hx2
    simp [perContextLevel, hx2, show ¬ ((next x : ℕ) < 2) by omega]

-- The candidate moves `0 ↦ 2` and `1 ↦ 3`; the true model moves `0 ↦ 3` and `1 ↦ 2`.
private noncomputable def perContextCandidate :
    ContextualDecisionProcess (Fin 4) Unit perContextLevel :=
  perContextModel ![2, 3, 2, 2] (by decide)

private noncomputable def perContextTrue :
    ContextualDecisionProcess (Fin 4) Unit perContextLevel :=
  perContextModel ![3, 2, 2, 2] (by decide)

-- The test function `f(x, a, r, x') = 1` if `x' = 2` and `-1` otherwise.
private def perContextTest : Fin 4 × Unit × ℝ × Fin 4 → ℝ := fun p => if p.2.2.2 = 2 then 1 else -1

private theorem stepLaw_perContextModel (next : Fin 4 → Fin 4) (hnext) (x : Fin 4) :
    (perContextModel next hnext).stepLaw x () = Measure.dirac ((0 : ℝ), next x) := by
  simp [ContextualDecisionProcess.stepLaw, perContextModel, PMF.toMeasure_pure,
    Measure.dirac_prod_dirac]

private theorem misfitAt_perContextTest (x : Fin 4) :
    misfitAt perContextTrue perContextCandidate (fun _ => ()) perContextTest x =
      (if (![2, 3, 2, 2] : Fin 4 → Fin 4) x = 2 then 1 else -1) -
        (if (![3, 2, 2, 2] : Fin 4 → Fin 4) x = 2 then 1 else -1) := by
  simp only [misfitAt, perContextTrue, perContextCandidate, stepLaw_perContextModel]
  rw [integral_dirac, integral_dirac]
  rfl

private theorem integral_perContextInit (f : Fin 4 → ℝ) :
    ∫ x, f x ∂perContextInit.toMeasure = (f 0 + f 1) / 2 := by
  rw [PMF.integral_eq_sum]
  simp [perContextInit, Fin.sum_univ_four, ENNReal.toReal_inv]
  ring

private theorem contextLaw_perContextTrue (π : Fin 4 → Unit) :
    perContextTrue.contextLaw π 0 = perContextInit := rfl

private theorem iSup_misfitAt_perContextTest (x : Fin 4) :
    ⨆ f : ({perContextTest, -perContextTest} : Set (Fin 4 × Unit × ℝ × Fin 4 → ℝ)),
        misfitAt perContextTrue perContextCandidate (fun _ => ()) f x =
      |misfitAt perContextTrue perContextCandidate (fun _ => ()) perContextTest x| := by
  set c := misfitAt perContextTrue perContextCandidate (fun _ => ()) perContextTest x
  have hneg : misfitAt perContextTrue perContextCandidate (fun _ => ()) (-perContextTest) x =
      -c := misfitAt_neg _ _ _ _ _
  have hval : ∀ f : ({perContextTest, -perContextTest} : Set (Fin 4 × Unit × ℝ × Fin 4 → ℝ)),
      misfitAt perContextTrue perContextCandidate (fun _ => ()) f x ≤ |c| := by
    rintro ⟨f, hf⟩
    rcases hf with rfl | hf
    · exact le_abs_self c
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      rw [hneg]
      exact neg_le_abs c
  have hbdd : BddAbove (Set.range fun f : ({perContextTest, -perContextTest} :
      Set (Fin 4 × Unit × ℝ × Fin 4 → ℝ)) =>
        misfitAt perContextTrue perContextCandidate (fun _ => ()) f x) := by
    refine ⟨|c|, ?_⟩
    rintro _ ⟨f, rfl⟩
    exact hval f
  refine le_antisymm (ciSup_le hval) ?_
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact le_ciSup hbdd ⟨perContextTest, Set.mem_insert _ _⟩
  · rw [abs_of_nonpos hc]
    exact le_ciSup_of_le hbdd ⟨-perContextTest, Set.mem_insert_of_mem _ rfl⟩ hneg.ge

/-- **The witnessed model misfit can be smaller than the average of per-context suprema.** There
are models $M^\star$ and $M'$ of a contextual decision process with horizon $1$, four contexts and
one action, and a finite symmetric class $\mathcal{F}$ of measurable test functions bounded by $1$,
such that at step $0$, with $M^\star$ the true model, the witnessed model misfit of $M'$ is
$\mathcal{W} = 0$ while the average over $x_0 \sim P_0$ of the per-context suprema
$\sup_{f \in \mathcal{F}} \big( \mathbb{E}_{M'_{x_0, a_0}} f - \mathbb{E}_{M^\star_{x_0, a_0}}
f \big)$ is $2$. The proof takes contexts $0, 1$ on the first level and $2, 3$ on the second, the
uniform initial distribution on $\{0, 1\}$, zero rewards, $M^\star$ moving $0 \mapsto 3$ and
$1 \mapsto 2$, $M'$ moving $0 \mapsto 2$ and $1 \mapsto 3$, and $\mathcal{F} = \{f, -f\}$ with
$f(x, a, r, x') = 1$ if $x' = 2$ and $-1$ otherwise: the difference for $f$ is $2$ at the context
$0$ and $-2$ at the context $1$.

Source: derived here, for the witnessed model misfit of W. Sun, N. Jiang, A. Krishnamurthy,
A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and
Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933;
arXiv:1811.08540v3, Definition 3, which takes one test function for all contexts. -/
theorem exists_witnessedMisfit_lt_avgPerContextMisfit :
    ∃ (level : Fin 4 → Fin (1 + 1)) (Mstar M' : ContextualDecisionProcess (Fin 4) Unit level)
      (𝓕 : Set (Fin 4 × Unit × ℝ × Fin 4 → ℝ)), 𝓕.Finite ∧ (∀ f ∈ 𝓕, -f ∈ 𝓕) ∧
      (∀ f ∈ 𝓕, Measurable f ∧ ∀ z, |f z| ≤ 1) ∧
      witnessedMisfit Mstar (fun _ => ()) (fun _ => ()) M' 0 𝓕 = 0 ∧
      avgPerContextMisfit Mstar (fun _ => ()) (fun _ => ()) M' 0 𝓕 = 2 := by
  have h0 : ∫ x, misfitAt perContextTrue perContextCandidate (fun _ => ()) perContextTest x
      ∂(perContextTrue.contextLaw (fun _ => ()) 0).toMeasure = 0 := by
    rw [contextLaw_perContextTrue, integral_perContextInit, misfitAt_perContextTest,
      misfitAt_perContextTest]
    norm_num
  have h0' : ∫ x, misfitAt perContextTrue perContextCandidate (fun _ => ()) (-perContextTest) x
      ∂(perContextTrue.contextLaw (fun _ => ()) 0).toMeasure = 0 := by
    simp only [misfitAt_neg, integral_neg, h0, neg_zero]
  have hmeas : Measurable perContextTest :=
    (Measurable.of_discrete (f := fun y : Fin 4 => if y = 2 then (1 : ℝ) else -1)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hbd : ∀ z, |perContextTest z| ≤ 1 := fun z => by
    simp only [perContextTest]
    split_ifs <;> norm_num
  refine ⟨perContextLevel, perContextTrue, perContextCandidate,
    {perContextTest, -perContextTest}, (Set.finite_singleton _).insert _, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rcases hf with rfl | hf
    · exact Set.mem_insert_of_mem _ rfl
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      rw [neg_neg]
      exact Set.mem_insert _ _
  · intro f hf
    rcases hf with rfl | hf
    · exact ⟨hmeas, hbd⟩
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      exact ⟨hmeas.neg, fun z => by simpa using hbd z⟩
  · refine le_antisymm (iSup₂_le fun f hf => ?_)
      (le_iSup₂_of_le perContextTest (Set.mem_insert _ _) (by rw [h0, EReal.coe_zero]))
    rcases hf with rfl | hf
    · rw [h0, EReal.coe_zero]
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      rw [h0', EReal.coe_zero]
  · rw [avgPerContextMisfit, contextLaw_perContextTrue, integral_perContextInit,
      iSup_misfitAt_perContextTest, iSup_misfitAt_perContextTest, misfitAt_perContextTest,
      misfitAt_perContextTest]
    norm_num

end PerContextExample

end Witness

end Cslib.Algorithms.Lean.MarkovDecision
