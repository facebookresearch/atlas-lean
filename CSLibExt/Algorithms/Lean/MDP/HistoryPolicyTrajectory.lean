/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The law of the infinite trajectory of a history-dependent policy

A history-dependent randomized policy `π` in a finite MDP, started from a state `s₀`, generates an
infinite trajectory `(x₀, a₀, x₁, a₁, …)`: `x₀ = s₀`, the action `a_t` is drawn from the action law
of `π` after the history `(x₀, a₀, …, x_t)`, and the next state `x_{t+1}` from the transition
probabilities `p(· | x_t, a_t)`. This module builds the law of that trajectory on `ℕ → S × A` with
Mathlib's Ionescu–Tulcea trajectory measure, and shows that the law of its first `t` transitions is
the finite trajectory law `HistoryPolicy.law`.

## Main definitions

* `History.ofTrajectory ω t`: the history of the first `t` transitions of a trajectory `ω`.
* `HistoryPolicy.trajectoryMeasure M hM π s₀`: the law of the infinite trajectory.

## Main statements

* `HistoryPolicy.trajectoryMeasure_ofTrajectory_eq`: the probability that the first `t`
  transitions are `h` is the mass of `h` under `HistoryPolicy.law`.
* `HistoryPolicy.integral_comp_ofTrajectory`: the expectation of a function of the first `t`
  transitions is the finite sum against `HistoryPolicy.law`.

## Implementation notes

The point at time `n` of the trajectory is the pair `(x_n, a_n)`. Given the pairs at times
`0, …, n`, the next pair is drawn by a kernel that draws `x_{n+1}` from `p(· | x_n, a_n)` and then
`a_{n+1}` from the action law of `π` after the history of the first `n + 1` transitions; the law of
the pair at time `0` is the point mass at `s₀` times the action law of `π` at the history `s₀`.
The law of the trajectory is the measure `ProbabilityTheory.Kernel.trajMeasure` of these kernels.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

universe u

namespace History

variable {S A : Type u}

-- The history of the first `t` transitions of a trajectory `ω`, whose point at time `n` is the
-- state and action `(x_n, a_n)`: the states at times `0, …, t` and the actions at times
-- `0, …, t - 1`.
@[nolint docBlame]
def ofTrajectory (ω : ℕ → S × A) : (t : ℕ) → History S A t
  | 0 => (ω 0).1
  | t + 1 => (ofTrajectory ω t, (ω t).2, (ω (t + 1)).1)

-- The history of the first `t` transitions depends only on the trajectory at times `0, …, t`.
theorem ofTrajectory_congr {ω ω' : ℕ → S × A} {t : ℕ} (h : ∀ i ≤ t, ω i = ω' i) :
    ofTrajectory ω t = ofTrajectory ω' t := by
  induction t with
  | zero => simp [ofTrajectory, h 0 le_rfl]
  | succ t ih =>
    simp only [ofTrajectory, ih fun i hi => h i (hi.trans t.le_succ), h t t.le_succ,
      h (t + 1) le_rfl]

-- The last state of the history of the first `t` transitions is the state at time `t`.
theorem last_ofTrajectory (ω : ℕ → S × A) (t : ℕ) : last t (ofTrajectory ω t) = (ω t).1 := by
  cases t <;> rfl

end History

namespace HistoryPolicy

variable {S A : Type u} {available : S → Set A}

-- The trajectory that extends the points at times `0, …, n` by repeating the point at time `n`.
@[nolint docBlame]
def extendPrefix (n : ℕ) (x : ↥(Iic n) → S × A) : ℕ → S × A :=
  fun i => if h : i ≤ n then x ⟨i, mem_Iic.2 h⟩ else x ⟨n, mem_Iic.2 le_rfl⟩

theorem extendPrefix_frestrictLe (n : ℕ) (ω : ℕ → S × A) {i : ℕ} (hi : i ≤ n) :
    extendPrefix n (frestrictLe n ω) i = ω i := by
  simp [extendPrefix, hi, frestrictLe, Finset.restrict]

variable [Fintype S] [Fintype A]
variable (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available) (s₀ : S)

omit [Fintype S] in
private theorem sum_actionLaw (t : ℕ) (h : History S A t) : ∑ a, π.actionLaw t h a = 1 := by
  have := PMF.tsum_coe (π.actionLaw t h)
  rwa [tsum_fintype] at this

section Law

variable [DecidableEq S]

private theorem law_zero (s : S) : law M hM π s₀ 0 s = if s = s₀ then 1 else 0 := by
  rw [law, PMF.ofFintype_apply]
  by_cases hs : s = s₀ <;>
    simp [hs, weight, factors, History.origin]

private theorem law_succ (t : ℕ) (h : History S A t) (a : A) (y : S) :
    law M hM π s₀ (t + 1) (h, a, y) =
      law M hM π s₀ t h * π.actionLaw t h a * ENNReal.ofReal (M.prob (History.last t h) a y) := by
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      ENNReal.ofReal_ne_top),
    law_toReal_apply_succ, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hM.1 _ _ _)]

end Law

variable [MeasurableSpace S] [MeasurableSingletonClass S]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

-- The law of the next state and action after the points at times `0, …, n`: the next state `y`
-- with probability `p(y | x_n, a_n)`, then the next action by the action law of `π` after the
-- history of the first `n + 1` transitions.
@[nolint docBlame]
noncomputable def stepPMF (n : ℕ) (x : ↥(Iic n) → S × A) : PMF (S × A) :=
  PMF.ofFintype (fun q =>
    ENNReal.ofReal (M.prob (extendPrefix n x n).1 (extendPrefix n x n).2 q.1) *
      π.actionLaw (n + 1)
        (History.ofTrajectory (extendPrefix n x) n, (extendPrefix n x n).2, q.1) q.2) (by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_actionLaw, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hM.1 _ _ y, hM.2, ENNReal.ofReal_one])

-- The kernel of the next point given the points at times `0, …, n`.
@[nolint docBlame]
noncomputable def stepKernel (n : ℕ) : Kernel (↥(Iic n) → S × A) (S × A) :=
  Kernel.ofFunOfCountable fun x => (stepPMF M hM π n x).toMeasure

instance (n : ℕ) : IsMarkovKernel (stepKernel M hM π n) :=
  ⟨fun x => by
    change IsProbabilityMeasure (stepPMF M hM π n x).toMeasure
    infer_instance⟩

-- The law of the point at time `0`: the state `s₀` and an action drawn by the action law of `π`
-- at the history `s₀`.
@[nolint docBlame]
noncomputable def initialMeasure : Measure (S × A) :=
  ((π.actionLaw 0 s₀).map fun a => (s₀, a)).toMeasure

instance : IsProbabilityMeasure (initialMeasure π s₀) := by
  unfold initialMeasure
  infer_instance

/-- **Law of the infinite trajectory of a history-dependent policy.** Let a finite MDP have
states $S$, actions $A$ with sets $A(s)$ of available actions and transition probabilities
$p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, let $\pi$ be a history-dependent
randomized policy, which assigns to every history $h_t = (x_0, a_0, \dots, x_t)$ a probability
distribution $\pi(\cdot \mid h_t)$ on $A(x_t)$, and let $s_0 \in S$. The law of the infinite
trajectory $(x_0, a_0, x_1, a_1, \dots)$ that $\pi$ generates from $s_0$ is the probability
measure on $(S \times A)^{\mathbb{N}}$ given by the Ionescu–Tulcea theorem for the initial law
of $(x_0, a_0)$, under which $x_0 = s_0$ and $a_0 \sim \pi(\cdot \mid s_0)$, and the kernels that
give the law of $(x_{t+1}, a_{t+1})$ after $(x_0, a_0, \dots, x_t, a_t)$, under which
$x_{t+1} \sim p(\cdot \mid x_t, a_t)$ and then $a_{t+1} \sim \pi(\cdot \mid h_{t+1})$.

In Lean, the MDP is `M : MDP S A ℝ` on finite types `S` and `A` with `hM : M.Stochastic`, the
policy is `π : HistoryPolicy available`, and a trajectory is `ω : ℕ → S × A`, the point `ω t`
being `(x_t, a_t)`; the σ-algebras on `S` and `A` are any in which singletons are measurable,
which on finite types are the discrete ones. The measure is Mathlib's Ionescu–Tulcea trajectory
measure `ProbabilityTheory.Kernel.trajMeasure`.

Source: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning:
Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1 (pp. 3–4): "the agent
starts at some state $s_0 \sim \mu$; at each time step $t = 0, 1, 2, \dots$, the agent first
observes the current state $s_t$, then selects an action $a_t \in \mathcal{A}$, receives the
immediate reward $r_t = r(s_t, a_t)$, and finally observes the next state
$s_{t+1} \sim P(\cdot \mid s_t, a_t)$", "At time $t$, the action is sampled as
$a_t \sim \pi(\cdot \mid \tau_t)$", and its values are expectations "with respect to the
randomness of the trajectory". The start here is a fixed state $s_0$, the histories record no
rewards, and the actions are restricted to the sets $A(s)$. -/
noncomputable def trajectoryMeasure : Measure (ℕ → S × A) :=
  Kernel.trajMeasure (X := fun _ => S × A) (initialMeasure π s₀) (stepKernel M hM π)

instance : IsProbabilityMeasure (trajectoryMeasure M hM π s₀) := by
  unfold trajectoryMeasure
  infer_instance

omit [Fintype S] [Fintype A] in
-- On the countable discrete space of the points at times `0, …, n`, every set is measurable.
private theorem measurableSet_prefix [Finite S] [Finite A] (n : ℕ) (E : Set (↥(Iic n) → S × A)) :
    MeasurableSet E :=
  (Set.to_countable E).measurableSet

omit [Fintype S] [Fintype A] in
-- Every function of the history of the first `t` transitions is measurable.
theorem measurable_comp_ofTrajectory [Finite S] [Finite A] {β : Type*} [MeasurableSpace β] (t : ℕ)
    (g : History S A t → β) : Measurable fun ω : ℕ → S × A => g (History.ofTrajectory ω t) := by
  have h : (fun ω : ℕ → S × A => g (History.ofTrajectory ω t)) =
      (fun x => g (History.ofTrajectory (extendPrefix t x) t)) ∘ frestrictLe t := by
    funext ω
    exact congrArg g (History.ofTrajectory_congr fun i hi =>
      (extendPrefix_frestrictLe t ω hi).symm)
  rw [h]
  exact (measurable_of_countable _).comp (measurable_frestrictLe t)

private theorem trajectoryMeasure_map_zero :
    (trajectoryMeasure M hM π s₀).map (fun ω => ω 0) = initialMeasure π s₀ := by
  have h_decomp : (fun (f : ℕ → S × A) => f 0) =
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S × A)) ∘ frestrictLe 0 := by
    ext ω <;> rfl
  rw [h_decomp, ← Measure.map_map
    (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S × A)).measurable
    (measurable_frestrictLe 0)]
  unfold trajectoryMeasure Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S × A)).measurable
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S × A)).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

private theorem trajectoryMeasure_compProd (n : ℕ) :
    (trajectoryMeasure M hM π s₀).map (frestrictLe n) ⊗ₘ stepKernel M hM π n =
      (trajectoryMeasure M hM π s₀).map (fun ω => (frestrictLe n ω, ω (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => S × A)

variable [DecidableEq S]

-- The probability that the first `t` transitions of the trajectory are `h` and that the action at
-- time `t` is `a` is the mass of `h` under `HistoryPolicy.law` times `π(a | h)`.
theorem trajectoryMeasure_ofTrajectory_and (t : ℕ) (h : History S A t) (a : A) :
    trajectoryMeasure M hM π s₀ {ω | History.ofTrajectory ω t = h ∧ (ω t).2 = a} =
      law M hM π s₀ t h * π.actionLaw t h a := by
  induction t generalizing a with
  | zero =>
    classical
    have hset : {ω : ℕ → S × A | History.ofTrajectory ω 0 = h ∧ (ω 0).2 = a} =
        (fun ω : ℕ → S × A => ω 0) ⁻¹' {(h, a)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
      rfl
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      trajectoryMeasure_map_zero, initialMeasure,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply, law_zero]
    by_cases hs : h = s₀
    · subst hs
      rw [tsum_eq_single a fun b hb => by simp [Prod.ext_iff, Ne.symm hb]]
      simp
    · simp [Prod.ext_iff, hs]
  | succ t ih =>
    obtain ⟨h', a', y⟩ := h
    set E : Set (↥(Iic t) → S × A) := {x | History.ofTrajectory (extendPrefix t x) t = h' ∧
      (extendPrefix t x t).2 = a'}
    have hE : frestrictLe t ⁻¹' E = {ω | History.ofTrajectory ω t = h' ∧ (ω t).2 = a'} := by
      ext ω
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq,
        History.ofTrajectory_congr fun i hi => extendPrefix_frestrictLe t ω hi,
        extendPrefix_frestrictLe t ω le_rfl]
    have hset : {ω : ℕ → S × A | History.ofTrajectory ω (t + 1) = (h', a', y) ∧ (ω (t + 1)).2 = a} =
        (fun ω : ℕ → S × A => (frestrictLe t ω, ω (t + 1))) ⁻¹' (E ×ˢ {(y, a)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        History.ofTrajectory, Prod.ext_iff]
      rw [show (frestrictLe t ω ∈ E) = (ω ∈ frestrictLe t ⁻¹' E) from rfl, hE]
      simp only [Set.mem_ofPred_eq]
      tauto
    have hpair : Measurable fun ω : ℕ → S × A => (frestrictLe t ω, ω (t + 1)) :=
      (measurable_frestrictLe t).prodMk (measurable_pi_apply _)
    have hconst : ∀ x ∈ E, stepKernel M hM π t x {(y, a)} =
        ENNReal.ofReal (M.prob (History.last t h') a' y) * π.actionLaw (t + 1) (h', a', y) a := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      change (stepPMF M hM π t x).toMeasure {(y, a)} = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF,
        PMF.ofFintype_apply]
      simp only
      rw [hx1, hx2, ← hx1, History.last_ofTrajectory]
    rw [hset, ← Measure.map_apply hpair ((measurableSet_prefix t E).prod
        (measurableSet_singleton _)), ← trajectoryMeasure_compProd,
      Measure.compProd_apply_prod (measurableSet_prefix t E) (measurableSet_singleton _),
      setLIntegral_congr_fun (measurableSet_prefix t E) hconst, setLIntegral_const,
      Measure.map_apply (measurable_frestrictLe t) (measurableSet_prefix t E), hE, ih h' a',
      law_succ]
    ring

/-- **Finite-dimensional marginals of the law of the infinite trajectory.** Let a finite MDP have
states $S$, actions $A$ with sets $A(s)$ of available actions and transition probabilities
$p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, let $\pi$ be a history-dependent
randomized policy and let $s_0 \in S$. Under the law of the infinite trajectory
$(x_0, a_0, x_1, a_1, \dots)$ that $\pi$ generates from $s_0$, for every $t$ and every history
$h = (s'_0, a'_0, \dots, s'_t)$ of $t$ transitions, the probability that
$(x_0, a_0, \dots, x_t) = h$ is
$\prod_{j=0}^{t-1} \pi(a'_j \mid h_j) \, p(s'_{j+1} \mid s'_j, a'_j)$ when $s'_0 = s_0$, where
$h_j = (s'_0, a'_0, \dots, s'_j)$, and $0$ otherwise: the mass of $h$ under the finite trajectory
law.

In Lean, the event is `{ω | History.ofTrajectory ω t = h}` under `trajectoryMeasure M hM π s₀`,
and the finite trajectory law is `HistoryPolicy.law M hM π s₀ t`.

Source: the trajectory of A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun,
*Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1
(pp. 3–4); the source does not state this identity. -/
theorem trajectoryMeasure_ofTrajectory_eq (t : ℕ) (h : History S A t) :
    trajectoryMeasure M hM π s₀ {ω | History.ofTrajectory ω t = h} = law M hM π s₀ t h := by
  have hset : {ω : ℕ → S × A | History.ofTrajectory ω t = h} =
      ⋃ a ∈ (univ : Finset A), {ω | History.ofTrajectory ω t = h ∧ (ω t).2 = a} := by
    ext ω
    simp
  rw [hset, measure_biUnion_finset]
  · simp only [trajectoryMeasure_ofTrajectory_and, ← Finset.mul_sum, sum_actionLaw, mul_one]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun ω ha hb => hab (ha.2.symm.trans hb.2)
  · intro a _
    have : {ω : ℕ → S × A | History.ofTrajectory ω t = h ∧ (ω t).2 = a} =
        frestrictLe t ⁻¹' {x | History.ofTrajectory (extendPrefix t x) t = h ∧
          (extendPrefix t x t).2 = a} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage,
        History.ofTrajectory_congr fun i hi => extendPrefix_frestrictLe t ω hi,
        extendPrefix_frestrictLe t ω le_rfl]
    rw [this]
    exact measurable_frestrictLe t (measurableSet_prefix t _)

omit [Fintype S] [Fintype A] [DecidableEq S] in
private theorem measurableSet_ofTrajectory_eq [Finite S] [Finite A] (t : ℕ) (h : History S A t) :
    MeasurableSet {ω : ℕ → S × A | History.ofTrajectory ω t = h} := by
  have : {ω : ℕ → S × A | History.ofTrajectory ω t = h} =
      frestrictLe t ⁻¹' {x | History.ofTrajectory (extendPrefix t x) t = h} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      History.ofTrajectory_congr fun i hi => extendPrefix_frestrictLe t ω hi]
  rw [this]
  exact measurable_frestrictLe t (measurableSet_prefix t _)

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] [DecidableEq S] in
private theorem eq_sum_indicator (t : ℕ) (g : History S A t → ℝ) :
    (fun ω : ℕ → S × A => g (History.ofTrajectory ω t)) =
      fun ω => ∑ h, {ω' : ℕ → S × A | History.ofTrajectory ω' t = h}.indicator
        (fun _ => g h) ω := by
  funext ω
  rw [Finset.sum_eq_single (History.ofTrajectory ω t)]
  · simp
  · intro h _ hh
    exact Set.indicator_of_notMem (fun (hω : History.ofTrajectory ω t = h) => hh hω.symm) _
  · simp

omit [DecidableEq S] in
-- A function of the history of the first `t` transitions is integrable.
theorem integrable_comp_ofTrajectory (t : ℕ) (g : History S A t → ℝ) :
    Integrable (fun ω => g (History.ofTrajectory ω t)) (trajectoryMeasure M hM π s₀) := by
  rw [eq_sum_indicator]
  exact integrable_finsetSum _ fun h _ =>
    (integrable_const (g h)).indicator (measurableSet_ofTrajectory_eq t h)

-- The expectation of a real function `g` of the first `t` transitions of the trajectory is the
-- sum of `g` against `HistoryPolicy.law`.
theorem integral_comp_ofTrajectory (t : ℕ) (g : History S A t → ℝ) :
    ∫ ω, g (History.ofTrajectory ω t) ∂trajectoryMeasure M hM π s₀ =
      ∑ h, (law M hM π s₀ t h).toReal * g h := by
  rw [eq_sum_indicator, integral_finsetSum _ fun h _ =>
    (integrable_const (g h)).indicator (measurableSet_ofTrajectory_eq t h)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [integral_indicator_const _ (measurableSet_ofTrajectory_eq t h), measureReal_def,
    trajectoryMeasure_ofTrajectory_eq, smul_eq_mul]

end HistoryPolicy

end Cslib.Algorithms.Lean.MarkovDecision
