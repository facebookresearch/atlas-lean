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

In decision making with structured observations (DMSO), a model `M` maps each decision `π : D`
to a probability measure `M π` on pairs `(r, o)` of a real reward `r` and an observation `o : O`.
The mean reward is `f^M(π) = ∫ r ∂M π`, an optimal decision maximizes it, and over `T` rounds a
learner draws each decision from a law chosen from the past rewards and observations, which the
true model then generates. Its expected regret is `𝔼[∑_{t < T} (f^M(π_M) - f^M(π_t))]`, the
expectation over the interaction of the source's regret.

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

The source's regret (Eq. (7.3)) is a random variable: the law `p_t` of the decision of round `t`
depends on the history so far, and the source bounds the regret with high probability and writes
`𝔼[Reg]` for its mean. `regret` is that mean, the expectation over the law of the interaction of
the sum of the gaps `f^M(π_M) - f^M(π_t)`. Its optimal value is the supremum `⨆ π, f^M(π)`,
which is `f^M(π_M)` whenever an optimal decision `π_M` exists (`Model.iSup_meanReward_eq`); the
source writes `π_M ∈ argmax f^M`.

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

/-- **Model of decision making with structured observations.** A model is a probability kernel
`M` from decisions `π : D` to pairs `(r, o)` of a real reward and an observation `o : O`.

Source: introduced here, for the models of D. J. Foster and A. Rakhlin, lecture notes,
arXiv:2312.16730v2, Section 7.1 (Assumption 7.1), which are stated there as maps
`M : Π → Δ(R × O)` with rewards in `R ⊆ ℝ`. -/
structure Model (D O : Type*) [MeasurableSpace D] [MeasurableSpace O] where
  /-- The law of the reward and observation of each decision. -/
  kernel : Kernel D (ℝ × O)
  /-- Each decision gets a probability measure. -/
  isMarkovKernel_kernel : IsMarkovKernel kernel

attribute [instance] Model.isMarkovKernel_kernel

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

namespace Model

variable (M : Model D O)

/-- **Mean reward.** The mean reward of a decision `π` under a model `M` is
`f^M(π) = ∫ r ∂M(π)`, a Bochner integral, read as `0` when the reward is not integrable.

Source: introduced here, for the mean reward `f^M(π) = 𝔼^{M,π}[r]` of D. J. Foster and
A. Rakhlin, lecture notes, arXiv:2312.16730v2, Section 7.1, which is stated there for models
whose mean rewards lie in `[0, 1]`. -/
noncomputable def meanReward (π : D) : ℝ := ∫ x, x.1 ∂M.kernel π

-- API lemma, documented by its name: the mean reward is measurable in the decision.
theorem measurable_meanReward : Measurable M.meanReward :=
  ((measurable_fst.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ := M.kernel)).measurable

/-- **Bounded means.** A model has bounded means when every decision's reward is integrable with
mean in `[0, 1]`; the rewards themselves may be unbounded.

Source: D. J. Foster and A. Rakhlin, lecture notes, arXiv:2312.16730v2, Section 7.1 (after
Assumption 7.2). -/
def HasBoundedMeans : Prop :=
  ∀ π, Integrable (fun x : ℝ × O => x.1) (M.kernel π) ∧ M.meanReward π ∈ Set.Icc (0 : ℝ) 1

/-- **Optimal decision.** A decision `π` is optimal for a model `M` when it maximizes the mean
reward: `f^M(π') ≤ f^M(π)` for every decision `π'`.

Source: D. J. Foster and A. Rakhlin, lecture notes, arXiv:2312.16730v2, Section 7.1. -/
def IsOptimalDecision (π : D) : Prop := ∀ π', M.meanReward π' ≤ M.meanReward π

/-- **The optimal value is attained at an optimal decision.** If `π` is an optimal decision of a
model `M`, then `⨆ π', f^M(π') = f^M(π)`.

Source: derived here. -/
theorem iSup_meanReward_eq {π : D} (hπ : M.IsOptimalDecision π) :
    ⨆ π', M.meanReward π' = M.meanReward π := by
  have : Nonempty D := ⟨π⟩
  exact le_antisymm (ciSup_le hπ) (le_ciSup ⟨_, Set.forall_mem_range.2 hπ⟩ π)

end Model

-- Histories of `t` rounds: the decision, reward and observation of each round.
abbrev History (D O : Type*) (t : ℕ) : Type _ := Fin t → D × (ℝ × O)

/-- **Learner.** A learner is a sequence of probability kernels, the kernel of round `t + 1`
mapping each history of `t` rounds to the law `p_{t+1}` of the next decision.

Source: introduced here, for the learners of D. J. Foster and A. Rakhlin, lecture notes,
arXiv:2312.16730v2, Section 7.1, which are stated there as choosing at each round `t` a
distribution `p_t ∈ Δ(Π)` from the past rewards and observations. -/
structure Learner (D O : Type*) [MeasurableSpace D] [MeasurableSpace O] where
  /-- The kernel of round `t + 1`, from the histories of `t` rounds to the decisions. -/
  kernel (t : ℕ) : Kernel (History D O t) D
  /-- Each history gets a probability measure. -/
  isMarkovKernel_kernel (t : ℕ) : IsMarkovKernel (kernel t)

attribute [instance] Learner.isMarkovKernel_kernel

/-- **Law of the history.** For a model `M` and a learner `p`, the law on histories of `n` rounds
obtained by drawing at each round the decision from the learner's kernel applied to the history
so far and then the reward and observation from `M` at that decision; for `n = 0` it is the point
mass at the empty history.

Source: introduced here, for the protocol of D. J. Foster and A. Rakhlin, lecture notes,
arXiv:2312.16730v2, Section 7.1 (Assumption 7.1), which is stated there as drawing `π_t ∼ p_t`
and then `(r_t, o_t) ∼ M⋆(π_t)` for `t = 1, …, T`. -/
noncomputable def historyLaw (M : Model D O) (p : Learner D O) : (n : ℕ) → Measure (History D O n)
  | 0 => Measure.dirac default
  | n + 1 => (((historyLaw M p n) ⊗ₘ p.kernel n) ⊗ₘ
      Kernel.prodMkLeft (History D O n) M.kernel).map fun q => Fin.snoc q.1.1 (q.1.2, q.2)

/-- **Expected regret.** The expected regret of a learner `p` against a model `M` over `T`
rounds is `∑_{t < T} ∫ (⨆ π, f^M(π) - f^M(π_t)) dℙ`, the expectation under the law
`ℙ = historyLaw M p T` of the history of the sum of the gaps, where `π_t` is the decision of round
`t + 1`. The supremum `⨆ π, f^M(π)` is taken in `ℝ`, read as `0` when the mean rewards are not
bounded above, and the integral is a Bochner integral, read as `0` when its integrand is not
integrable; when the model has bounded means (`Model.HasBoundedMeans`), both are the true
supremum and expectation.

Source: introduced here, for the regret of D. J. Foster and A. Rakhlin, lecture notes,
arXiv:2312.16730v2, Section 7.1, Eq. (7.3), which is stated there as the random sum
`∑_{t=1}^T 𝔼_{π_t ∼ p_t}[f^{M⋆}(π_{M⋆}) - f^{M⋆}(π_t)]` over the realised history, for an
optimal decision `π_{M⋆}`. -/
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

/-- **Regret of a fixed decision.** If a learner draws the decision `π₀` at every round, its
regret against a model `M` over `T` rounds is `T (⨆ π, f^M(π) - f^M(π₀))`.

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

/-- **A bandit is a model with no observations.** A stochastic `k`-armed bandit `ν`, with reward
law `P_a` for the arm `a`, is the model with decisions the arms, the trivial observation, and
`M(a) = P_a ⊗ δ_()`.

Source: introduced here, for the `k`-armed case `Π = [k]` of the structured bandits of
D. J. Foster and A. Rakhlin, lecture notes, arXiv:2312.16730v2, Section 7.1, Example 7.1, which
are stated there as the case of no observations, `O = {∅}`. -/
noncomputable def ofBandit {k : ℕ} (ν : Bandit.StochasticBandit k) : Model (Fin k) Unit where
  kernel := Kernel.map ν.armKernel fun x => (x, ())
  isMarkovKernel_kernel := Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- **Mean rewards of a bandit.** The mean reward of the arm `a` in the model `ofBandit ν` is the
mean `μ_a = ∫ x dP_a(x)` of the bandit's arm `a`.

Source: derived here. -/
theorem meanReward_ofBandit {k : ℕ} (ν : Bandit.StochasticBandit k) (a : Fin k) :
    (ofBandit ν).meanReward a = ν.mean a := by
  simp only [Model.meanReward, ofBandit, Kernel.map_apply _ (by fun_prop : Measurable
    fun x : ℝ => (x, ())), Bandit.StochasticBandit.armKernel_apply, Bandit.StochasticBandit.mean]
  rw [integral_map (by fun_prop) (by fun_prop)]

end Cslib.MachineLearning.DecisionMaking
