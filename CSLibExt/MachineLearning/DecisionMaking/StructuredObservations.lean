/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel

/-!
# Decision making with structured observations

In decision making with structured observations, a model assigns each decision a joint law for a
real reward and an observation. The mean reward of a decision is the integral of the reward
coordinate under this law. An optimal decision maximizes that mean. In each round the learner draws
a decision using the previous history, then observes a reward and observation drawn from the true
model at that decision. The formal regret sums the integrals of the individual mean-reward gaps.

## Main definitions

* `Model`: a probability kernel from decisions to rewards and observations.
* `meanReward`, `HasBoundedMeans`, `IsOptimalDecision`: the mean reward `f^M`, the bounded-mean
  convention, and optimal decisions.
* `Learner`, `historyLaw`: history-dependent decision kernels and the law of the history they
  generate with a model.
* `regret`: the expected regret of a learner against a model.
* `ofBandit`: a stochastic `k`-armed bandit as a model with no observations.

## Main results

* `Model.iSup_meanReward_eq`: the largest mean reward is that of any optimal decision.
* `regret_const`: the regret of a learner that always plays the same decision.
* `meanReward_ofBandit`: the mean rewards of a bandit as a model are its arm means.

## Implementation notes

Foster and Rakhlin (Section 7.1) take a model to be a map `M : Π → Δ(R × O)` with `R ⊆ ℝ`; here
it is a probability kernel, measurable in the decision, so that the law of the interaction is
defined and the mean reward is measurable; on a countable decision space with measurable
singletons every map is one. Rewards are real, so the bounded-mean convention
`𝔼^{M,π}[r] ∈ [0, 1]` constrains only the means, and Gaussian rewards are allowed. A model class
`𝓜` is a set of models and realizability, `M⋆ ∈ 𝓜`, is membership; the definitions here are
about a single model, the true one.

Foster and Rakhlin's Eq. (7.3) sums gaps averaged over the decision law at each realised history. In
their bounded-mean setting with an optimal decision, `regret` measures the expectation of that
quantity. The Lean definition itself sums separate Bochner integrals and does not require bounded
means or an attained optimum.

The law `historyLaw` is built by the same recursion as main's canonical bandit model
`Bandit.canonicalLaw`, composing at each round the learner's kernel and the model with the law of
the history so far; that recursion is specific to arms and real rewards, so it is repeated here
for general decisions and observations. Rounds are counted from `0`: the coordinate `t` of a
history holds round `t + 1`.

The source's other special cases are remarks here: contextual bandits with i.i.d. contexts take
decisions to be maps from contexts to actions and the context as the observation (Example 7.2),
and episodic reinforcement learning takes decisions to be policies and the trajectory as the
observation (Example 7.3).

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2, Section 7.1 (Assumptions 7.1 and 7.2, the
  bounded-mean convention, Eq. (7.3), Examples 7.1–7.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.DecisionMaking

/-- **Model of decision making with structured observations.** A model is a probability kernel from
a measurable decision space to pairs consisting of a real reward and an observation in a measurable
observation space.

Source: construction based on Foster and Rakhlin, arXiv:2312.16730v2, §7.1, Assumption 7.1. They
assign each decision a law on reward–observation pairs; the kernel here also requires measurability
in the decision. -/
structure Model (D O : Type*) [MeasurableSpace D] [MeasurableSpace O] where
  /-- The law of the reward and observation of each decision. -/
  kernel : Kernel D (ℝ × O)
  /-- Each decision gets a probability measure. -/
  isMarkovKernel_kernel : IsMarkovKernel kernel

attribute [instance] Model.isMarkovKernel_kernel

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

namespace Model

variable (M : Model D O)

/-- **Mean reward.** For a model $M$ and decision $a$, the mean reward is the Bochner integral of
the reward coordinate under the joint law $M(a)$. It is zero by convention if this coordinate is not
integrable.

Source: Foster and Rakhlin, arXiv:2312.16730v2, §7.1, define the mean reward by expectation and
assume it lies in $[0,1]$. -/
noncomputable def meanReward (π : D) : ℝ := ∫ x, x.1 ∂M.kernel π

-- API lemma, documented by its name: the mean reward is measurable in the decision.
theorem measurable_meanReward : Measurable M.meanReward :=
  ((measurable_fst.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ := M.kernel)).measurable

/-- **Bounded means.** For every decision, the reward coordinate is integrable and its mean lies in
$[0,1]$. The reward draws need not themselves be bounded.

Source: D. J. Foster and A. Rakhlin, lecture notes, arXiv:2312.16730v2, Section 7.1 (after
Assumption 7.2). -/
def HasBoundedMeans : Prop :=
  ∀ π, Integrable (fun x : ℝ × O => x.1) (M.kernel π) ∧ M.meanReward π ∈ Set.Icc (0 : ℝ) 1

/-- **Optimal decision.** A decision $a$ is optimal if every decision has mean reward at most that
of $a$.

Source: D. J. Foster and A. Rakhlin, lecture notes, arXiv:2312.16730v2, Section 7.1. -/
def IsOptimalDecision (π : D) : Prop := ∀ π', M.meanReward π' ≤ M.meanReward π

/-- **The optimal value is attained at an optimal decision.** If a decision $a$ maximizes the
model's mean reward function $f$, then $\sup_b f(b)=f(a)$, where $b$ ranges over all decisions.

Source: derived here. -/
theorem iSup_meanReward_eq {π : D} (hπ : M.IsOptimalDecision π) :
    ⨆ π', M.meanReward π' = M.meanReward π := by
  have : Nonempty D := ⟨π⟩
  exact le_antisymm (ciSup_le hπ) (le_ciSup ⟨_, Set.forall_mem_range.2 hπ⟩ π)

end Model

-- Histories of `t` rounds: the decision, reward and observation of each round.
abbrev History (D O : Type*) (t : ℕ) : Type _ := Fin t → D × (ℝ × O)

/-- **Learner.** For each history length $t$, a learner supplies a probability kernel from histories
of $t$ decision–reward–observation triples to the next decision.

Source: construction based on Foster and Rakhlin, arXiv:2312.16730v2, §7.1, where a learner chooses
each round's decision distribution from past data. -/
structure Learner (D O : Type*) [MeasurableSpace D] [MeasurableSpace O] where
  /-- The kernel from histories of the preceding rounds to the next decision. -/
  kernel (t : ℕ) : Kernel (History D O t) D
  /-- Each history gets a probability measure. -/
  isMarkovKernel_kernel (t : ℕ) : IsMarkovKernel (kernel t)

attribute [instance] Learner.isMarkovKernel_kernel

/-- **Law of the history.** The law of a history of zero rounds is the point mass at the empty
history. At each subsequent round, draw the next decision from the learner's kernel at the current
history, draw the reward and observation jointly from the model at that decision, and append the
triple.

Source: construction based on the sampling protocol of Foster and Rakhlin, arXiv:2312.16730v2, §7.1,
Assumption 7.1. -/
noncomputable def historyLaw (M : Model D O) (p : Learner D O) : (n : ℕ) → Measure (History D O n)
  | 0 => Measure.dirac default
  | n + 1 => (((historyLaw M p n) ⊗ₘ p.kernel n) ⊗ₘ
      Kernel.prodMkLeft (History D O n) M.kernel).map fun q => Fin.snoc q.1.1 (q.1.2, q.2)

/-- **Expected regret.** Let $V$ be the real supremum of the model's decision means, with value zero
if they are unbounded above. For a history of $T$ rounds, let $A_t$ denote the decision at
zero-based index $t$, and let $f$ denote the model's mean reward. Regret sums, over those indices,
the Bochner integrals of $V-f(A_t)$ under the full history law. A nonintegrable gap contributes zero
at its own index.

Source: construction motivated by D. J. Foster and A. Rakhlin, arXiv:2312.16730v2, §7.1, Eq. (7.3).
Their quantity uses an optimal decision and averages each gap over the decision law at the realised
history. -/
noncomputable def regret (M : Model D O) (p : Learner D O) (T : ℕ) : ℝ :=
  ∑ t : Fin T, ∫ h, ((⨆ π, M.meanReward π) - M.meanReward (h t).1) ∂historyLaw M p T

private theorem measurable_snoc (n : ℕ) :
    Measurable fun q : (History D O n × D) × (ℝ × O) => (Fin.snoc q.1.1 (q.1.2, q.2) :
      History D O (n + 1)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; fun_prop
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)

instance (M : Model D O) (p : Learner D O) (n : ℕ) : IsProbabilityMeasure (historyLaw M p n) := by
  induction n with
  | zero => simp only [historyLaw]; infer_instance
  | succ n ih =>
    simp only [historyLaw]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_snoc n).aemeasurable).2 inferInstance

-- Under a learner that always plays `π₀`, every decision of the history is `π₀`.
private theorem map_decision_historyLaw_const (M : Model D O) (π₀ : D)
    (p : Learner D O) (hp : ∀ t, p.kernel t = Kernel.const _ (Measure.dirac π₀)) :
    ∀ (n : ℕ) (t : Fin n), (historyLaw M p n).map (fun h => (h t).1) = Measure.dirac π₀ := by
  intro n
  induction n with
  | zero => exact fun t => t.elim0
  | succ n ih =>
    intro t
    simp only [historyLaw]
    rw [Measure.map_map (by fun_prop) (measurable_snoc n)]
    refine Fin.lastCases ?_ (fun j => ?_) t
    · have : (fun h : History D O (n + 1) => (h (Fin.last n)).1) ∘
          (fun q : (History D O n × D) × (ℝ × O) => (Fin.snoc q.1.1 (q.1.2, q.2) :
            History D O (n + 1))) = Prod.snd ∘ Prod.fst := by
        funext q; simp
      rw [this, ← Measure.map_map measurable_snd measurable_fst]
      change (((historyLaw M p n ⊗ₘ p.kernel n) ⊗ₘ _).fst).snd = _
      rw [Measure.fst_compProd, Measure.snd_compProd, hp, Measure.const_comp]
      simp
    · have : (fun h : History D O (n + 1) => (h (Fin.castSucc j)).1) ∘
          (fun q : (History D O n × D) × (ℝ × O) => (Fin.snoc q.1.1 (q.1.2, q.2) :
            History D O (n + 1))) = (fun h : History D O n => (h j).1) ∘ Prod.fst ∘ Prod.fst := by
        funext q; simp
      have hfst : ((historyLaw M p n ⊗ₘ p.kernel n) ⊗ₘ
          Kernel.prodMkLeft (History D O n) M.kernel).map (Prod.fst ∘ Prod.fst) =
          historyLaw M p n := by
        rw [← Measure.map_map measurable_fst measurable_fst]
        change (((historyLaw M p n ⊗ₘ p.kernel n) ⊗ₘ _).fst).fst = _
        rw [Measure.fst_compProd, Measure.fst_compProd]
      rw [this, ← Measure.map_map (by fun_prop) (measurable_fst.comp measurable_fst), hfst, ih j]

/-- **Regret of a fixed decision.** Suppose decision singletons are measurable and every learner
kernel is the constant point mass at the same decision $a$. Let $f$ be the model's mean reward and
let $V$ be its real supremum over decisions, with value zero if the means are unbounded above. Over
$T$ rounds the regret is $T(V-f(a))$.

Source: derived here. -/
theorem regret_const [MeasurableSingletonClass D] (M : Model D O) (π₀ : D) (p : Learner D O)
    (hp : ∀ t, p.kernel t = Kernel.const _ (Measure.dirac π₀)) (T : ℕ) :
    regret M p T = T * ((⨆ π, M.meanReward π) - M.meanReward π₀) := by
  have key : ∀ t : Fin T, ∫ h, ((⨆ π, M.meanReward π) - M.meanReward (h t).1) ∂historyLaw M p T =
      (⨆ π, M.meanReward π) - M.meanReward π₀ := fun t => by
    rw [← integral_map (f := fun π : D => (⨆ π, M.meanReward π) - M.meanReward π)
      (by fun_prop : Measurable fun h : History D O T => (h t).1).aemeasurable
      (by rw [map_decision_historyLaw_const M π₀ p hp T t]; exact aestronglyMeasurable_dirac),
      map_decision_historyLaw_const M π₀ p hp T t, integral_dirac]
  rw [regret, sum_congr rfl fun t _ => key t, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **A bandit is a model with no observations.** The decisions are the arms of a stochastic
$k$-armed bandit. At each arm the joint law is the pushforward of its reward law by the map sending
each reward to that reward paired with the unique observation.

Source: finite-armed instance of the singleton-observation setting of Foster and Rakhlin,
arXiv:2312.16730v2, §7.1, Example 7.1. -/
noncomputable def ofBandit {k : ℕ} (ν : Bandit.StochasticBandit k) : Model (Fin k) Unit where
  kernel := Kernel.map ν.armKernel fun x => (x, ())
  isMarkovKernel_kernel := Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- **Mean rewards of a bandit.** For every arm of a stochastic bandit, the mean reward in the
associated singleton-observation model equals the bandit's original arm mean.

Source: derived here. -/
theorem meanReward_ofBandit {k : ℕ} (ν : Bandit.StochasticBandit k) (a : Fin k) :
    (ofBandit ν).meanReward a = ν.mean a := by
  simp only [Model.meanReward, ofBandit, Kernel.map_apply _ (by fun_prop : Measurable
    fun x : ℝ => (x, ())), Bandit.StochasticBandit.armKernel_apply, Bandit.StochasticBandit.mean]
  rw [integral_map (by fun_prop) (by fun_prop)]

end Cslib.MachineLearning.DecisionMaking
