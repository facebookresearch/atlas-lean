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
* `nthReward`, `histMean`: the rewards of an arm read off a history and their means;
  `nthReward_detRun`, `histMean_detRun`: on the stacks, the run of a deterministic policy reads the
  entries of each arm's stack in order; `detRun_apply_fst`: its arm in each round is the policy's
  choice after the earlier rounds.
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

/-! ### Rewards read off a history -/

/-- **Rewards of an arm read off a history.** Let $k\ge 1$, let $h$ be a history of $t$ rounds of
a $k$-armed bandit, with arms in $\{0,\dots,k-1\}$, let $i$ be an arm and let $m\ge 0$. The value
is the reward of the $(m+1)$-th round of $h$ in which arm $i$ is played, and $0$ if arm $i$ is
played at most $m$ times in $h$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and
beyond”, Proc. COLT 2011, PMLR 19 (2011), 359–376, Section 2 (writes the reward of round $t$ as
$X_t=X_{A_t,N_{A_t}(t)}$, the $N_{A_t}(t)$-th reward of the arm $A_t$ chosen); reading these
rewards off a history, with the value $0$ for a missing reward, is introduced here.

In Lean, rounds are counted from `0`: the coordinate `u : Fin t` of `h` holds round $u+1$, and it
is the $(m+1)$-th round in which arm `i` is played when `(h u).1 = i` and arm `i` is played $m$
times in the rounds before it. -/
def nthReward {t : ℕ} (i : Fin k) (h : History k t) (m : ℕ) : ℝ :=
  ∑ u : Fin t, if (h u).1 = i ∧ pullCount i (Fin.take u u.isLt.le h) = m then (h u).2 else 0

private theorem pullCount_take_castSucc_snoc {t : ℕ} (i : Fin k) (h : History k t)
    (p : Fin k × ℝ) (u : Fin t) :
    pullCount i (Fin.take (u.castSucc : ℕ) u.castSucc.isLt.le
      (Fin.snoc h p : History k (t + 1))) = pullCount i (Fin.take u u.isLt.le h) := by
  change pullCount i (Fin.take (u : ℕ) _ (Fin.snoc h p : History k (t + 1))) = _
  rw [← Fin.take_init (u : ℕ) u.isLt.le, Fin.init_snoc]

private theorem pullCount_take_last_snoc {t : ℕ} (i : Fin k) (h : History k t)
    (p : Fin k × ℝ) :
    pullCount i (Fin.take (Fin.last t : ℕ) (Fin.last t).isLt.le
      (Fin.snoc h p : History k (t + 1))) = pullCount i h := by
  change pullCount i (Fin.take t _ (Fin.snoc h p : History k (t + 1))) = _
  rw [← Fin.take_init t le_rfl, Fin.init_snoc, Fin.take_eq_self]

theorem nthReward_snoc {t : ℕ} (i : Fin k) (h : History k t) (a : Fin k) (y : ℝ) (m : ℕ) :
    nthReward i (Fin.snoc h (a, y) : History k (t + 1)) m =
      nthReward i h m + if a = i ∧ pullCount i h = m then y else 0 := by
  rw [nthReward, nthReward, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pullCount_take_castSucc_snoc,
    pullCount_take_last_snoc]

theorem measurable_nthReward {t : ℕ} (i : Fin k) (m : ℕ) :
    Measurable fun h : History k t ↦ nthReward i h m :=
  Finset.measurable_sum _ fun u _ ↦ Measurable.ite
    (((measurable_pi_apply u).fst (measurableSet_singleton i)).inter
      (((measurable_pullCount i).comp (History.measurable_take _ _))
        (measurableSet_singleton m)))
    (measurable_pi_apply u).snd measurable_const

/- On the stacks `x`, the history of a deterministic policy reads the entries of each arm's stack
in order: its entry `m` for arm `i` is `x m i` if arm `i` is played more than `m` times, and `0`
otherwise. -/
theorem nthReward_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (i : Fin k)
    (m : ℕ) : ∀ n, nthReward i (detRun f x n) m =
      if m < pullCount i (detRun f x n) then x m i else 0
  | 0 => by simp [nthReward, pullCount]
  | n + 1 => by
    rw [detRun_succ, nthReward_snoc, pullCount_snoc, nthReward_detRun f x i m n]
    by_cases ha : f n (detRun f x n) = i
    · subst ha
      simp only [true_and, ite_true]
      rcases lt_trichotomy m (pullCount (f n (detRun f x n)) (detRun f x n)) with hlt | rfl | hgt
      · have h1 : m < pullCount (f n (detRun f x n)) (detRun f x n) + 1 := by omega
        simp [hlt, h1, hlt.ne']
      · simp
      · have h1 : ¬ m < pullCount (f n (detRun f x n)) (detRun f x n) + 1 := by omega
        simp [hgt.not_gt, hgt.ne, h1]
    · simp [ha]

/-- **Empirical means read off a history.** Let $k\ge 1$, let $h$ be a history of $t$ rounds of a
$k$-armed bandit, with arms in $\{0,\dots,k-1\}$, let $i$ be an arm and let $s\ge 0$. For $m\ge 0$
let $y_m$ be the reward of the $(m+1)$-th round of $h$ in which arm $i$ is played, and $y_m=0$ if
there is no such round. The value is $\frac1s\sum_{m<s}y_m$ for $s\ge 1$, and $0$ for $s=0$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, “Action elimination and stopping conditions for
the multi-armed bandit and reinforcement learning problems”, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3 (uses the average reward $\hat p^t_a$ of an arm $a$ in play
after $t$ samples of it); the definition for every history and every $s$, with the value $0$ for a
missing reward and for $s=0$, is introduced here.

In Lean, $y_m$ is `nthReward i h m` and the value is `(∑ m ∈ range s, nthReward i h m) / s`, the
division by `0` giving `0`. -/
noncomputable def histMean {t : ℕ} (h : History k t) (s : ℕ) (i : Fin k) : ℝ :=
  (∑ m ∈ range s, nthReward i h m) / s

theorem measurable_histMean {t : ℕ} (s : ℕ) (i : Fin k) :
    Measurable fun h : History k t ↦ histMean h s i :=
  (Finset.measurable_sum _ fun m _ ↦ measurable_nthReward i m).div_const _

theorem histMean_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) {n s : ℕ}
    {i : Fin k} (hs : s ≤ pullCount i (detRun f x n)) :
    histMean (detRun f x n) s i = (∑ m ∈ range s, x m i) / s := by
  unfold histMean
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  rw [nthReward_detRun, ite_eq_left ((mem_range.1 hm).trans_le hs)]

/- The arm of round `u` of a run of a deterministic policy is the policy's choice after the run's
first `u` rounds. -/
theorem detRun_apply_fst (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) :
    ∀ (n : ℕ) (u : Fin n), (detRun f x n u).1 = f u (detRun f x u)
  | 0, u => u.elim0
  | n + 1, u => by
    induction u using Fin.lastCases with
    | last => rw [detRun_succ, Fin.snoc_last]; rfl
    | cast u => rw [detRun_succ, Fin.snoc_castSucc]; exact detRun_apply_fst f x n u

end Cslib.MachineLearning.Bandit
