/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.IndexTails

/-!
# The horizon-dependent two-arm UCB$^\ast$ policy

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5 (p. 7).
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit.GaussianCommitComparison

/-- **Horizon-dependent upper confidence index.** Given a horizon $T$, let $s$ be the number of
observations of an arm and $\hat\mu$ their mean. Its index is $+\infty$ for $s=0$ and otherwise
$\hat\mu+\sqrt{2\log(T/s)/s}$. The policy uses this index before round $T$; the formula is total
also outside that range, with real logarithm of zero and square root of a negative number both zero.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5, line 3 (p. 7).
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
noncomputable def horizonIndex (T : ℕ) {t : ℕ} (h : History 2 t) (i : Fin 2) : EReal :=
  let s := pullCount i h
  if s = 0 then ⊤ else
    ((UCB.rewardSum i h / s + horizonBonus T s : ℝ) : EReal)

/-- **Action selected by the horizon index.** On a two-arm history at known horizon $T$, choose
arm zero if its upper confidence index is at least as large as that of arm one; otherwise choose
arm one. An unobserved arm has infinite index.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5 (p. 7).
The source does not prescribe a tie rule.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
noncomputable def ucbStarArm (T : ℕ) {t : ℕ} (h : History 2 t) : Fin 2 :=
  if horizonIndex T h 1 ≤ horizonIndex T h 0 then 0 else 1

private theorem index_le_chosen (T : ℕ) {t : ℕ} (h : History 2 t) (i : Fin 2) :
    horizonIndex T h i ≤ horizonIndex T h (ucbStarArm T h) := by
  unfold ucbStarArm
  split_ifs with hc <;> fin_cases i <;> simp_all [le_of_lt]

private theorem measurable_index (T : ℕ) {t : ℕ} (i : Fin 2) :
    Measurable (fun h : History 2 t ↦ horizonIndex T h i) := by
  have hc := measurable_pullCount (n := t) i
  have hr := (measurable_of_countable (fun s : ℕ ↦ (s : ℝ))).comp hc
  have hb := (measurable_of_countable (fun s : ℕ ↦ horizonBonus T s)).comp hc
  exact Measurable.ite (hc (measurableSet_singleton 0)) measurable_const
    (measurable_coe_real_ereal.comp (((UCB.measurable_rewardSum i).div hr).add hb))

/-- **Measurability of the horizon-index choice.** For a fixed horizon $T$ and history length $t$,
the chosen arm is measurable from the product space of observed arm–reward pairs to the discrete
two-arm space.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5 (p. 7).
Measurability is stated here for the least-index tie convention.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem measurable_ucbStarArm (T t : ℕ) : Measurable (ucbStarArm T : History 2 t → Fin 2) :=
  Measurable.ite (measurableSet_le (measurable_index T 1) (measurable_index T 0))
    measurable_const measurable_const

/-- **Two-arm UCB$^\ast$ with a known horizon.** For a horizon $T$, first pull each unobserved arm,
then choose an arm maximizing its empirical mean plus $\sqrt{2\log(T/s)/s}$ for its own number
$s$ of pulls. If the indices tie, choose arm zero. Each action kernel is the point mass at this
choice given the previous arm–reward history.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5 (p. 7).
The source specifies no tie rule; this policy chooses arm zero when the indices coincide.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
noncomputable def ucbStar (T : ℕ) : Policy 2 where
  kernel t := Kernel.deterministic (ucbStarArm T) (measurable_ucbStarArm T t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_ucbStarArm T t)

/-- **Horizon-index history on fixed reward stacks.** Given the horizon $T$ and two sequences of
rewards, run the horizon-index rule and append the next unused reward of each chosen arm. The
result at time $t$ is the length-$t$ arm–reward history, with arm zero chosen on ties.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6),
Algorithm 5 (p. 7).
This is the deterministic reward-stack realization of the policy.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
noncomputable abbrev starRun (T : ℕ) (X : ℕ → Fin 2 → ℝ) (t : ℕ) : History 2 t :=
  detRun (fun _ h ↦ ucbStarArm T h) X t

private theorem index_run (T t : ℕ) (X : ℕ → Fin 2 → ℝ) (i : Fin 2) :
    horizonIndex T (starRun T X t) i =
      let s := pullCount i (starRun T X t)
      if s = 0 then ⊤ else ((UCB.empMean (fun r ↦ X r i) s +
        horizonBonus T s : ℝ) : EReal) := by
  simp only [horizonIndex, starRun, UCB.rewardSum_detRun, UCB.empMean]

/-- **Pathwise count of high empirical scores.** Fix two reward stacks, a horizon $T$, arms $a,i$,
a positive integer $m$ and thresholds $b,\theta$. The horizon-index rule is UCB$^\ast$ with
horizon $T$. Suppose the fixed-count index of arm $a$ is strictly above $b$ for every count
$1\le s\le T$, and the horizon bonus at $m\le s\le T$ is at
most $b-\theta$. Then, in the first $T$ rounds of the horizon-index rule run on these reward
stacks (each round taking the chosen arm's next unused reward, ties to arm zero), arm $i$ is
played at most $m$ plus the number of counts $1\le s\le T$ at which its own stack average is at
least $\theta$.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6;
states the UCB$^\ast$ index in Algorithm 5 and gives Theorem 8, both on p. 7); the source
does not state this inequality.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem pullCount_starRun_le_of_good (T : ℕ) (X : ℕ → Fin 2 → ℝ) (a i : Fin 2)
    {m : ℕ} (hm : 0 < m) (b θ : ℝ)
    (hbest : ∀ s ∈ Icc 1 T, b < UCB.empMean (fun r ↦ X r a) s +
      horizonBonus T s)
    (hsmall : ∀ s ∈ Icc m T, horizonBonus T s ≤ b - θ) :
    pullCount i (starRun T X T) ≤ m +
      #((Icc 1 T).filter fun s ↦ θ ≤ UCB.empMean (fun r ↦ X r i) s) := by
  have inv (t : ℕ) (ht : t ≤ T) : ∀ s ∈ Ico m (pullCount i (starRun T X t)),
      θ ≤ UCB.empMean (fun r ↦ X r i) s := by
    induction t with
    | zero => simp [starRun, detRun, pullCount]
    | succ t ih =>
      intro s hs
      let h := starRun T X t
      have hc : pullCount i (starRun T X (t+1)) =
          pullCount i h + if ucbStarArm T h = i then 1 else 0 := by
        rw [starRun, detRun_succ, pullCount_snoc]
      rw [hc] at hs
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hs
      by_cases hs' : s < pullCount i h
      · exact ih (by omega) s (mem_Ico.mpr ⟨hlo, hs'⟩)
      have hch : ucbStarArm T h = i := by by_contra hh; simp [hh] at hhi; omega
      have heq : pullCount i h = s := by simp [hch] at hhi; omega
      have hspos : 0 < s := hm.trans_le hlo
      have hsT : s ≤ T := heq ▸ (pullCount_le i h).trans (by omega)
      change pullCount i (starRun T X t) = s at heq
      change ucbStarArm T (starRun T X t) = i at hch
      have hi' := index_le_chosen T (starRun T X t) a
      rw [hch, index_run, index_run] at hi'
      dsimp only at hi'
      rw [heq, ite_eq_right hspos.ne'] at hi'
      by_cases ha : pullCount a (starRun T X t) = 0
      · rw [ite_eq_left ha] at hi'
        exact False.elim ((EReal.coe_lt_top _).not_ge hi')
      · have hal : pullCount a (starRun T X t) ∈ Icc 1 T := mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero ha, (pullCount_le a h).trans (by omega)⟩
        have hb := hbest _ hal
        have hbonus := hsmall s (mem_Icc.mpr ⟨hlo, hsT⟩)
        rw [ite_eq_right ha, EReal.coe_le_coe_iff] at hi'
        linarith
  have hsub : Ico m (pullCount i (starRun T X T)) ⊆
      (Icc 1 T).filter (fun s ↦ θ ≤ UCB.empMean (fun r ↦ X r i) s) := by
    intro s hs
    obtain ⟨hl, hu⟩ := mem_Ico.mp hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.trans_le hl, hu.le.trans (pullCount_le i _)⟩,
      inv T le_rfl s hs⟩
  have h := card_le_card hsub
  rw [Nat.card_Ico] at h
  omega

end Cslib.MachineLearning.Bandit.GaussianCommitComparison
