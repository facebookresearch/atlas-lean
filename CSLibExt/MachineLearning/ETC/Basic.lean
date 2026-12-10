/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.Basic

/-!
# The explore-then-commit policy

Explore-then-commit with parameter `m` (T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*,
Section 6.1, Algorithm 1) plays the `k` arms in turn in its first `m k` rounds, and in every later
round the arm whose mean reward over those rounds is largest.

## Main definitions

* `etcArm m h`: the arm explore-then-commit plays after the history `h`.
* `etc m`: explore-then-commit as a policy (`Bandit.Policy`) of the canonical bandit model.

## Main statements

* `measurable_etcArm`: the arm chosen is a measurable function of the history, and the kernels
  of `etc m` are the point masses at `etcArm m` (`etc_kernel`), so that the run of `etc m` on the
  reward stacks `x` is `detRun (fun _ h ↦ etcArm m h) x`
  (`Bandit.rewardStackLaw_eq_map_detRun`, `Bandit.integral_canonicalLaw_eq_integral_detRun`).
* `pullCount_detRun_etcArm_mul`: on all stacks, the first `m k` rounds of the run play each arm
  exactly `m` times, and `pullCount_detRun_etcArm_le_of_le` bounds the counts of earlier
  horizons by `m`.
* `etcArm_detRun_of_mul_le`: every later round plays the least arm at which the mean of the first
  `m` entries of the stack is largest.
* `pullCount_detRun_etcArm`: the pull counts of every horizon `n ≥ m k`.
* `pullCount_detRun_etcArm_le`: for all arms `i` and `a` and every horizon `n`, the pull count of
  `i` is at most `m`, plus `n - m k` when the mean of the first `m` entries of the stack of `a` is
  at most that of `i`.

## Conventions

Arms and rounds are counted from `0`, as in `Bandit.History`: the source's arm `i` is `i - 1`, and
the arm chosen after a history of `t` rounds is the arm of the source's round `t + 1`. In a round
`t + 1 ≤ m k` the source plays its arm `((t + 1) mod k) + 1`, which is the Lean arm `(t + 1) % k`.
The source breaks ties in the argmax arbitrarily; here they are broken toward the least arm, as
for UCB(δ) (`UCB.ucbArm`): the arm chosen is `((List.finRange k).argmax v).getD 0`, the first
maximizer of the means `v` in the list `0, 1, …, k - 1`. As for UCB(δ), the rewards of an arm are
summed with `UCB.rewardSum`, and the mean of the first `s` entries of a stack is `UCB.empMean`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.UCB

namespace Cslib.MachineLearning.ETC

variable {k : ℕ}

/-! ### The least maximizing arm -/

/- The first maximizer of `v` in the list `0, 1, …, k - 1` is `j` if and only if `v` is largest
at `j` and at no smaller arm. -/
private theorem getD_argmax_finRange_eq_iff [NeZero k] (v : Fin k → ℝ) (j : Fin k) :
    ((List.finRange k).argmax v).getD 0 = j ↔ (∀ a, v a ≤ v j) ∧ ∀ a, v j ≤ v a → j ≤ a := by
  obtain ⟨c, hc⟩ : ∃ c, (List.finRange k).argmax v = some c := by
    refine Option.ne_none_iff_exists'.mp fun h' ↦ ?_
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'
  rw [hc, Option.getD_some]
  constructor
  · rintro rfl
    obtain ⟨-, h1, h2⟩ := List.argmax_eq_some_iff.mp hc
    refine ⟨fun a ↦ h1 a (List.mem_finRange a), fun a ha ↦ ?_⟩
    have := h2 a (List.mem_finRange a) ha
    rwa [List.idxOf_finRange, List.idxOf_finRange] at this
  · rintro ⟨h1, h2⟩
    have := List.argmax_eq_some_iff.mpr ⟨List.mem_finRange j, fun a _ ↦ h1 a,
      fun a _ ha ↦ by rw [List.idxOf_finRange, List.idxOf_finRange]; exact h2 a ha⟩
    rw [hc] at this
    exact Option.some_injective _ this

private theorem le_getD_argmax_finRange [NeZero k] (v : Fin k → ℝ) (a : Fin k) :
    v a ≤ v (((List.finRange k).argmax v).getD 0) :=
  ((getD_argmax_finRange_eq_iff v _).mp rfl).1 a

private theorem measurable_getD_argmax_finRange [NeZero k] :
    Measurable fun v : Fin k → ℝ ↦ ((List.finRange k).argmax v).getD 0 := by
  refine measurable_to_countable' fun j ↦ ?_
  have hset : (fun v : Fin k → ℝ ↦ ((List.finRange k).argmax v).getD 0) ⁻¹' {j} =
      {v | (∀ a, v a ≤ v j) ∧ ∀ a, v j ≤ v a → j ≤ a} := by
    ext v
    exact getD_argmax_finRange_eq_iff v j
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply j))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply a))

/-! ### The arm and the policy -/

/-- **Arm chosen by explore-then-commit.** Let $k \ge 1$ and $m \ge 0$ be integers, and consider a
history $(a_1, x_1, \dots, a_t, x_t)$ of $t \ge 0$ rounds of a $k$-armed bandit, with arms in
$\{1, \dots, k\}$. When $t \ge mk$, for each arm $i$ let $T_i(mk)$ be the number of rounds
$s \le mk$ with $a_s = i$ and let $\hat\mu_i(mk) = \frac{1}{T_i(mk)} \sum_{s \le mk,\ a_s = i} x_s$
be the mean of the rewards of arm $i$ in the first $mk$ rounds, taken to be $0$ when
$T_i(mk) = 0$. The arm chosen by explore-then-commit with parameter $m$ in round $t + 1$ is
$((t + 1) \bmod k) + 1$ when $t + 1 \le mk$, and otherwise the least arm at which the mean is
largest, $\min \{ i : \hat\mu_i(mk) = \max_{1 \le j \le k} \hat\mu_j(mk) \}$.

The parameter $m = 0$ is allowed: no round then explores.

In Lean, arms and rounds are counted from $0$, the source's arm $i$ being $i - 1$: applied to the
history `h : History k t` of the first $t$ rounds, `etcArm m h` is the arm of round $t + 1$, which
for $t < mk$ is the arm $(t + 1) \bmod k$, written `Fin.ofNat k (t + 1)`. The mean is
`rewardSum i h' / pullCount i h'` (`UCB.rewardSum`, `pullCount`) on the first $mk$ rounds `h'` of
`h`, where $x / 0 = 0$ is Lean's convention, and the least maximizer of the means `v` is
`((List.finRange k).argmax v).getD 0`, the first maximizer of `v` in the list $0, 1, \dots, k - 1$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, free online edition
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Algorithm 1 (breaks ties in the
argmax arbitrarily); the least maximizing arm is taken here. -/
noncomputable def etcArm [NeZero k] (m : ℕ) {t : ℕ} (h : History k t) : Fin k :=
  if ht : t < m * k then Fin.ofNat k (t + 1)
  else ((List.finRange k).argmax fun i ↦ rewardSum i (Fin.take (m * k) (not_lt.mp ht) h) /
    pullCount i (Fin.take (m * k) (not_lt.mp ht) h)).getD 0

theorem etcArm_of_lt [NeZero k] (m : ℕ) {t : ℕ} (h : History k t) (ht : t < m * k) :
    etcArm m h = Fin.ofNat k (t + 1) :=
  dite_eq_left ht

theorem etcArm_of_le [NeZero k] (m : ℕ) {t : ℕ} (h : History k t) (ht : m * k ≤ t) :
    etcArm m h = ((List.finRange k).argmax fun i ↦ rewardSum i (Fin.take (m * k) ht h) /
      pullCount i (Fin.take (m * k) ht h)).getD 0 :=
  dite_eq_right (not_lt.mpr ht)

/-- **The arm chosen by explore-then-commit is measurable.** Let $k \ge 1$, $m \ge 0$ and
$t \ge 0$ be integers. The arm chosen by explore-then-commit with parameter $m$ (`etcArm`) after a
history of $t$ rounds is a measurable function of the history, for the σ-algebra of the histories
(`History`) and the discrete σ-algebra on the arms.

In Lean, `measurable_etcArm m t` is about the histories of the first $t$ rounds, after which
explore-then-commit chooses the arm of round $t + 1$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, free online edition
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Algorithm 1 (defines the arm);
the source does not state its measurability. -/
theorem measurable_etcArm [NeZero k] (m t : ℕ) :
    Measurable (etcArm m : History k t → Fin k) := by
  by_cases ht : t < m * k
  · have e : (etcArm m : History k t → Fin k) = fun _ ↦ Fin.ofNat k (t + 1) :=
      funext fun h ↦ etcArm_of_lt m h ht
    rw [e]
    exact measurable_const
  · have ht' : m * k ≤ t := not_lt.mp ht
    have e : (etcArm m : History k t → Fin k) = fun h ↦ ((List.finRange k).argmax fun i ↦
        rewardSum i (Fin.take (m * k) ht' h) / pullCount i (Fin.take (m * k) ht' h)).getD 0 :=
      funext fun h ↦ etcArm_of_le m h ht'
    rw [e]
    refine measurable_getD_argmax_finRange.comp (measurable_pi_iff.2 fun i ↦ ?_)
    exact ((measurable_rewardSum i).comp (History.measurable_take _ ht')).div
      ((measurable_of_countable Nat.cast).comp
        ((measurable_pullCount i).comp (History.measurable_take _ ht')))

/-- **The explore-then-commit policy.** Let $k \ge 1$ and $m \ge 0$ be integers. The
explore-then-commit policy with parameter $m$ for $k$ arms is the policy (`Policy`)
$\pi = (\pi_t)_{t \ge 1}$ for which $\pi_t$ maps a history $h$ of $t - 1$ rounds to the probability
measure on the arms that puts mass $1$ on the arm chosen by explore-then-commit with parameter $m$
(`etcArm`) after $h$.

In Lean, rounds are counted from $0$: the kernel `(etc m).kernel t` maps a history `h` of $t$
rounds to the point mass at `etcArm m h`, and it is the source's $\pi_{t+1}$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, free online edition
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Algorithm 1 (breaks ties in the
argmax arbitrarily); the least maximizing arm is taken here. -/
noncomputable def etc [NeZero k] (m : ℕ) : Policy k where
  kernel t := Kernel.deterministic (etcArm m) (measurable_etcArm m t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_etcArm m t)

theorem etc_kernel [NeZero k] (m t : ℕ) :
    (etc (k := k) m).kernel t = Kernel.deterministic (etcArm m) (measurable_etcArm m t) :=
  rfl

/-! ### The run on reward stacks -/

/- The first `t` rounds of the run of a deterministic policy over `n ≥ t` rounds are its run over
`t` rounds. -/
private theorem take_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) {t n : ℕ}
    (htn : t ≤ n) : Fin.take t htn (detRun f x n) = detRun f x t := by
  induction n, htn using Nat.le_induction with
  | base => exact Fin.take_eq_self _
  | succ n htn ih => rw [detRun_succ, ← Fin.take_init t htn, Fin.init_snoc, ih]

/- In each block of `k` consecutive rounds `t + 1`, the arm `(t + 1) % k` takes each value once,
so in the first `m k` rounds it takes each value `m` times. -/
open Fin.NatCast in
private theorem sum_range_mul_ite_ofNat_succ [NeZero k] (m : ℕ) (i : Fin k) :
    (∑ t ∈ range (m * k), if Fin.ofNat k (t + 1) = i then 1 else 0) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, sum_range_add, ih, Finset.sum_range]
    congr 1
    have e : ∀ j : Fin k, Fin.ofNat k (m * k + (j : ℕ) + 1) = j + 1 := fun j ↦ by
      rw [Fin.ofNat_eq_cast]
      push_cast
      simp
    simp_rw [e, ← eq_sub_iff_add_eq]
    simp

/- On the stacks `x`, the run of `etcArm m` over `n ≤ m k` rounds plays the arm `i` in the rounds
`t + 1 ≤ n` with `(t + 1) % k = i` (`Fin.ofNat k (t + 1) = i`). -/
theorem pullCount_detRun_etcArm_of_le [NeZero k] (m : ℕ) (x : ℕ → Fin k → ℝ) (i : Fin k) :
    ∀ n ≤ m * k, pullCount i (detRun (fun _ h ↦ etcArm m h) x n) =
      ∑ t ∈ range n, if Fin.ofNat k (t + 1) = i then 1 else 0
  | 0, _ => by simp [pullCount]
  | n + 1, hn => by
    have hlt : n < m * k := by omega
    rw [detRun_succ, pullCount_snoc, pullCount_detRun_etcArm_of_le m x i n hlt.le,
      etcArm_of_lt m _ hlt, sum_range_succ]

/- On the stacks `x`, the first `m k` rounds of the run of `etcArm m` play each arm exactly `m`
times. -/
theorem pullCount_detRun_etcArm_mul [NeZero k] (m : ℕ) (x : ℕ → Fin k → ℝ) (i : Fin k) :
    pullCount i (detRun (fun _ h ↦ etcArm m h) x (m * k)) = m := by
  rw [pullCount_detRun_etcArm_of_le m x i _ le_rfl, sum_range_mul_ite_ofNat_succ]

/- On the stacks `x`, the run of `etcArm m` over `n ≤ m k` rounds plays each arm at most `m`
times. -/
theorem pullCount_detRun_etcArm_le_of_le [NeZero k] (m : ℕ) (x : ℕ → Fin k → ℝ) (i : Fin k)
    {n : ℕ} (hn : n ≤ m * k) : pullCount i (detRun (fun _ h ↦ etcArm m h) x n) ≤ m := by
  rw [pullCount_detRun_etcArm_of_le m x i n hn]
  exact (sum_le_sum_of_subset (range_subset_range.mpr hn)).trans_eq
    (sum_range_mul_ite_ofNat_succ m i)

/- On the stacks `x`, after `t ≥ m k` rounds, the run of `etcArm m` plays the least arm at which
the mean of the first `m` entries of the stack is largest. -/
theorem etcArm_detRun_of_mul_le [NeZero k] (m : ℕ) (x : ℕ → Fin k → ℝ) {t : ℕ}
    (ht : m * k ≤ t) :
    etcArm m (detRun (fun _ h ↦ etcArm m h) x t) =
      ((List.finRange k).argmax fun j ↦ empMean (fun s ↦ x s j) m).getD 0 := by
  rw [etcArm_of_le m _ ht, take_detRun _ x ht]
  congr 2
  funext j
  rw [rewardSum_detRun, pullCount_detRun_etcArm_mul]
  rfl

/- On the stacks `x`, if the run of `etcArm m` plays the arm `i` after `t ≥ m k` rounds, the mean
of the first `m` entries of the stack of every arm `a` is at most that of `i`. -/
theorem empMean_le_of_etcArm_detRun_eq [NeZero k] {m : ℕ} {x : ℕ → Fin k → ℝ} {t : ℕ}
    (ht : m * k ≤ t) {i : Fin k} (hi : etcArm m (detRun (fun _ h ↦ etcArm m h) x t) = i)
    (a : Fin k) : empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s i) m := by
  rw [etcArm_detRun_of_mul_le m x ht] at hi
  have h := le_getD_argmax_finRange (fun j ↦ empMean (fun s ↦ x s j) m) a
  rwa [hi] at h

/-- **Pull counts of explore-then-commit on reward stacks.** Let $k \ge 1$ and $m \ge 0$ be
integers and let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the reward stacks
of the arms. Let $\hat\mu_j = \frac{1}{m} \sum_{s = 1}^{m} x_{s,j}$ be the mean of the first $m$
entries of the stack of arm $j$, taken to be $0$ when $m = 0$, and let
$c = \min \{ j : \hat\mu_j = \max_{1 \le l \le k} \hat\mu_l \}$ be the least arm at which the
mean is largest. Run explore-then-commit with parameter $m$ (`etcArm`) on the stacks,
the reward of each round being the next unused entry of the stack of the arm it plays (`detRun`).
Then for every horizon $n \ge mk$ and every arm $i$, the number $T_i(n)$ of rounds among the first
$n$ that play arm $i$ (`pullCount`) is $m + (n - mk)$ if $i = c$, and $m$ otherwise.

In Lean, arms and stack entries are counted from $0$: the stack entry `x s j` is $x_{s+1, j+1}$,
the mean $\hat\mu_{j+1}$ is `empMean (fun s ↦ x s j) m` (`UCB.empMean`), where $x / 0 = 0$ is
Lean's convention, and $c - 1$ is the first maximizer of these means in the list
$0, 1, \dots, k - 1$, `((List.finRange k).argmax fun j ↦ empMean (fun s ↦ x s j) m).getD 0`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, free online edition
<https://tor-lattimore.com/downloads/book/book.pdf>, the proof of Theorem 6.1, before (6.2)
(states that the first $mk$ rounds play each arm $m$ times and every later round one arm
maximizing the mean reward of those rounds, for $1 \le m \le n/k$); the source does not state the
counts on reward stacks. -/
theorem pullCount_detRun_etcArm [NeZero k] (m : ℕ) (x : ℕ → Fin k → ℝ) (i : Fin k) {n : ℕ}
    (hn : m * k ≤ n) :
    pullCount i (detRun (fun _ h ↦ etcArm m h) x n) =
      m + if ((List.finRange k).argmax fun j ↦ empMean (fun s ↦ x s j) m).getD 0 = i then
        n - m * k else 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp [pullCount_detRun_etcArm_mul]
  | succ n hn ih =>
    rw [detRun_succ, pullCount_snoc, ih, etcArm_detRun_of_mul_le m x hn]
    split_ifs <;> omega

/-- **Pull-count bound for explore-then-commit on reward stacks.** Let $k \ge 1$ and $m \ge 0$ be
integers and let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the reward stacks
of the arms. Let $\hat\mu_j = \frac{1}{m} \sum_{s = 1}^{m} x_{s,j}$ be the mean of the first $m$
entries of the stack of arm $j$, taken to be $0$ when $m = 0$. Run explore-then-commit with
parameter $m$ (`etcArm`) on the stacks, the reward of each round being the next unused entry of
the stack of the arm it plays (`detRun`). Then for every horizon $n \ge 0$ and all arms $i$ and
$a$, the number $T_i(n)$ of rounds among the first $n$ that play arm $i$ (`pullCount`) satisfies
$T_i(n) \le m + (n - mk)$ if $\hat\mu_a \le \hat\mu_i$, and $T_i(n) \le m$ otherwise, where
$n - mk = 0$ when $n < mk$.

In Lean, arms and stack entries are counted from $0$: the stack entry `x s j` is $x_{s+1, j+1}$,
the mean $\hat\mu_{j+1}$ is `empMean (fun s ↦ x s j) m` (`UCB.empMean`), where $x / 0 = 0$ is
Lean's convention, and $n - mk$ is the truncated subtraction of natural numbers.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, free online edition
<https://tor-lattimore.com/downloads/book/book.pdf>, the proof of Theorem 6.1, (6.2) and the
display after it (states the bound for the expected pull counts, with $a$ an optimal arm, for
$1 \le m \le n/k$); the source does not state it on reward stacks. -/
theorem pullCount_detRun_etcArm_le [NeZero k] (m : ℕ) (x : ℕ → Fin k → ℝ) (n : ℕ)
    (i a : Fin k) :
    pullCount i (detRun (fun _ h ↦ etcArm m h) x n) ≤
      m + if empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s i) m then n - m * k else 0 := by
  rcases le_total n (m * k) with hn | hn
  · exact (pullCount_detRun_etcArm_le_of_le m x i hn).trans (Nat.le_add_right _ _)
  · rw [pullCount_detRun_etcArm m x i hn]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have h := le_getD_argmax_finRange (fun j ↦ empMean (fun s ↦ x s j) m) a
      rw [h1] at h
      exact absurd h h2
    · exact Nat.add_le_add_left (Nat.zero_le _) _
    · exact le_rfl

end Cslib.MachineLearning.ETC
