/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw

/-!
# Deterministic policies in the reward-stack model

A deterministic policy chooses the arm of each round as a measurable function of the history:
its kernels are the point masses `π.kernel t = Kernel.deterministic (f t) _`. In the reward-stack
model (`rewardStackLaw`), the history of `n` rounds is then a function of the stacks: the run
`detRun f x n` that plays `f` on the stacks `x`, reading the reward of each round from the next
unused entry of the chosen arm's stack. This module shows that the reward-stack law is the image
of the law of the stacks under `x ↦ (x, detRun f x n)`.

## Main statements

* `detRun f x n`: the history of `n` rounds of the deterministic policy `f` on the stacks `x`.
* `rewardStackLaw_eq_map_detRun`: for a policy whose kernels are the point masses at `f t`, the
  reward-stack law is the image of the law of the stacks under `x ↦ (x, detRun f x n)`.
* `integral_canonicalLaw_eq_integral_detRun`: so the Bochner integral of a measurable real
  function of the history under the canonical law is its Bochner integral on `detRun f x n` under
  the law of the stacks. These are its expectations when it is integrable under the canonical law,
  equivalently when its composition with `detRun f · n` is integrable under the law of the stacks;
  otherwise both integrals are `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/- The history of `n` rounds of the deterministic policy `f` on the stacks `x`: in round `t + 1`,
the arm `a = f t h` chosen after the history `h` of the first `t` rounds, and the reward
`x (pullCount a h) a`, the next unused entry of `a`'s stack. -/
def detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) : (n : ℕ) → History k n
  | 0 => default
  | n + 1 => Fin.snoc (detRun f x n)
      (f n (detRun f x n), x (pullCount (f n (detRun f x n)) (detRun f x n)) (f n (detRun f x n)))

theorem detRun_succ (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (n : ℕ) :
    detRun f x (n + 1) = Fin.snoc (detRun f x n) (f n (detRun f x n),
      x (pullCount (f n (detRun f x n)) (detRun f x n)) (f n (detRun f x n))) :=
  rfl

theorem measurable_detRun {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t)) :
    ∀ n, Measurable fun x : ℕ → Fin k → ℝ ↦ detRun f x n
  | 0 => measurable_const
  | n + 1 => by
    have h := measurable_detRun hf n
    have e : (fun x : ℕ → Fin k → ℝ ↦ detRun f x (n + 1)) =
        Prod.snd ∘ (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
          (p.1.1, (Fin.snoc p.1.2 (p.2, p.1.1 (pullCount p.2 p.1.2) p.2) : History k (n + 1)))) ∘
          fun x ↦ ((x, detRun f x n), f n (detRun f x n)) := by
      funext x
      rfl
    rw [e]
    exact measurable_snd.comp ((measurable_step n).comp
      ((measurable_id.prodMk h).prodMk ((hf n).comp h)))

/- The kernel of the stacks and the history that reads only the history, for a deterministic
kernel. -/
theorem prodMkLeft_deterministic {t : ℕ} {g : History k t → Fin k} (hg : Measurable g) :
    Kernel.prodMkLeft (ℕ → Fin k → ℝ) (Kernel.deterministic g hg) =
      Kernel.deterministic (fun p : (ℕ → Fin k → ℝ) × History k t ↦ g p.2)
        (hg.comp measurable_snd) := by
  ext1 p
  rw [Kernel.prodMkLeft_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]

/- For a policy whose kernels are the point masses at the measurable maps `f t`, the reward-stack
law is the image of the law of the stacks under `x ↦ (x, detRun f x n)`. -/
theorem rewardStackLaw_eq_map_detRun (ν : StochasticBandit k) (π : Policy k)
    {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t)) :
    ∀ n, rewardStackLaw ν π n =
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map fun x ↦ (x, detRun f x n)
  | 0 => rfl
  | n + 1 => by
    have h1 : Measurable fun x : ℕ → Fin k → ℝ ↦ (x, detRun f x n) :=
      measurable_id.prodMk (measurable_detRun hf n)
    have h2 : Measurable fun a : (ℕ → Fin k → ℝ) × History k n ↦ (a, f n a.2) :=
      measurable_id.prodMk ((hf n).comp measurable_snd)
    rw [rewardStackLaw_succ, hπ n, prodMkLeft_deterministic, Measure.compProd_deterministic,
      rewardStackLaw_eq_map_detRun ν π hf hπ n, Measure.map_map h2 h1,
      Measure.map_map (measurable_step n) (h2.comp h1)]
    rfl

/- For a policy whose kernels are the point masses at the measurable maps `f t`, the Bochner
integral of a measurable real function `g` of the history under the canonical law is the Bochner
integral of `g (detRun f x n)` under the law of the stacks. These are the expectations of `g` when
it is integrable under the canonical law, equivalently when `x ↦ g (detRun f x n)` is integrable
under the law of the stacks; otherwise both integrals are `0`. -/
theorem integral_canonicalLaw_eq_integral_detRun (ν : StochasticBandit k) (π : Policy k)
    {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t)) (n : ℕ)
    {g : History k n → ℝ} (hg : Measurable g) :
    ∫ h, g h ∂canonicalLaw ν π n =
      ∫ x, g (detRun f x n) ∂Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law := by
  have h1 : Measurable fun x : ℕ → Fin k → ℝ ↦ (x, detRun f x n) :=
    measurable_id.prodMk (measurable_detRun hf n)
  rw [← map_snd_rewardStackLaw, rewardStackLaw_eq_map_detRun ν π hf hπ n,
    Measure.map_map measurable_snd h1,
    integral_map (measurable_snd.comp h1).aemeasurable hg.aestronglyMeasurable]
  rfl

end Cslib.MachineLearning.Bandit
