/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.Probability.SimpleRandomWalkMaximumDefs

/-!
# Path facts for the running maximum of a simple random walk

For a walk whose steps all equal `1` or `-1`, this file records the elementary facts about
`ProbabilityTheory.SimpleRandomWalkMaximum.walkPosition`,
`ProbabilityTheory.SimpleRandomWalkMaximum.runningMaximum` and
`ProbabilityTheory.SimpleRandomWalkMaximum.firstPassageTime` that follow from the definitions.

## Main results

* `walkPosition_modEq` and `abs_walkPosition_le`: $S_k \equiv k \pmod 2$ and $|S_k| \le k$.
* `max_zero_walkPosition_le_runningMaximum` and `runningMaximum_le`:
  $\max(0, S_n) \le M_n \le n$.
* `monotone_runningMaximum` and `runningMaximum_add_one_sub`: $M_n$ is nondecreasing and
  $M_{n+1} - M_n \in \{0, 1\}$.
* `firstPassageTime_le_iff`: $T_a \le n$ if and only if $M_n \ge a$.
* `isStoppingTime_firstPassageTime`: $T_a$ is a stopping time for every filtration to which
  the steps are adapted.
* `le_and_modEq_of_firstPassageTime_eq`: a finite value $k$ of $T_a$ satisfies $a \le k$ and
  $k \equiv a \pmod 2$.

## References

Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*.
-/

@[expose] public section

namespace ProbabilityTheory.SimpleRandomWalkMaximum

open MeasureTheory

variable {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}

@[simp]
lemma walkPosition_zero : walkPosition X 0 ω = 0 := by
  simp [walkPosition]

lemma walkPosition_add_one (k : ℕ) :
    walkPosition X (k + 1) ω = walkPosition X k ω + X k ω := by
  simp [walkPosition, Finset.sum_range_succ]

lemma runningMaximum_add_one (n : ℕ) :
    runningMaximum X (n + 1) ω = max (runningMaximum X n ω) (walkPosition X (n + 1) ω) :=
  partialSups_succ (fun k => walkPosition X k ω) n

/-- **Unit steps.** If every step $X_i(\omega)$ equals $1$ or $-1$, then consecutive positions
differ by one: $|S_{k+1}(\omega) - S_k(\omega)| = 1$ for every $k \ge 0$.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Basic Process* (steps taking the values $1$ and $-1$); derived here for a fixed
outcome $\omega$. -/
theorem abs_walkPosition_add_one_sub (hX : ∀ i, X i ω = 1 ∨ X i ω = -1) (k : ℕ) :
    |walkPosition X (k + 1) ω - walkPosition X k ω| = 1 := by
  rw [walkPosition_add_one, add_sub_cancel_left]
  rcases hX k with h | h <;> simp [h]

/-- **Parity of the position.** If every step $X_i(\omega)$ equals $1$ or $-1$, then
$S_k(\omega) \equiv k \pmod 2$ for every $k \ge 0$.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Basic Process*, where $X_n$ takes values in $\{-n, -n + 2, \ldots, n\}$; derived here
for a fixed outcome $\omega$. -/
theorem walkPosition_modEq (hX : ∀ i, X i ω = 1 ∨ X i ω = -1) (k : ℕ) :
    walkPosition X k ω ≡ k [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [walkPosition_add_one]
    push_cast
    rcases hX k with h | h <;> rw [h] <;> omega

/-- **Range of the position.** If every step $X_i(\omega)$ equals $1$ or $-1$, then
$|S_k(\omega)| \le k$ for every $k \ge 0$.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Basic Process*, where $X_n$ takes values in $\{-n, -n + 2, \ldots, n\}$; derived here
for a fixed outcome $\omega$. -/
theorem abs_walkPosition_le (hX : ∀ i, X i ω = 1 ∨ X i ω = -1) (k : ℕ) :
    |walkPosition X k ω| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [abs_le] at ih ⊢
    rw [walkPosition_add_one]
    push_cast
    rcases hX k with h | h <;> rw [h] <;> omega

/-- The running maximum starts at zero: $M_0(\omega) = S_0(\omega) = 0$. -/
@[simp]
theorem runningMaximum_zero : runningMaximum X 0 ω = 0 := by
  simp [runningMaximum]

/-- **Lower bound.** For every $n \ge 0$, $\max(0, S_n(\omega)) \le M_n(\omega)$, because the
running maximum includes times $0$ and $n$. No assumption on the steps is needed.

Derived here from the definition of the running maximum, which includes time zero as in
Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*. -/
theorem max_zero_walkPosition_le_runningMaximum (n : ℕ) :
    max 0 (walkPosition X n ω) ≤ runningMaximum X n ω :=
  max_le (by
      have h0 : walkPosition X 0 ω ≤ runningMaximum X n ω :=
        le_partialSups_of_le (fun k => walkPosition X k ω) (Nat.zero_le n)
      simpa using h0)
    (le_partialSups (fun k => walkPosition X k ω) n)

/-- **Upper bound.** If every step $X_i(\omega)$ equals $1$ or $-1$, then $M_n(\omega) \le n$
for every $n \ge 0$.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*: "Note that $Y_n$ takes values in the set $\{0, 1, \ldots, n\}$."
The form for a fixed outcome $\omega$ is derived here; the lower bound is
`max_zero_walkPosition_le_runningMaximum`. -/
theorem runningMaximum_le (hX : ∀ i, X i ω = 1 ∨ X i ω = -1) (n : ℕ) :
    runningMaximum X n ω ≤ n :=
  partialSups_le_iff.2 fun j hj =>
    ((le_abs_self _).trans (abs_walkPosition_le hX j)).trans (by exact_mod_cast hj)

/-- **Monotonicity.** For every outcome $\omega$, $n \mapsto M_n(\omega)$ is nondecreasing. No
assumption on the steps is needed.

Derived here from the definition of the running maximum. -/
theorem monotone_runningMaximum : Monotone fun n => runningMaximum X n ω :=
  partialSups_monotone fun k => walkPosition X k ω

/-- **Unit increments of the maximum.** If every step $X_i(\omega)$ equals $1$ or $-1$, then
$M_{n+1}(\omega) - M_n(\omega)$ is $0$ or $1$ for every $n \ge 0$.

Derived here from the definition of the running maximum. -/
theorem runningMaximum_add_one_sub (hX : ∀ i, X i ω = 1 ∨ X i ω = -1) (n : ℕ) :
    runningMaximum X (n + 1) ω - runningMaximum X n ω = 0 ∨
      runningMaximum X (n + 1) ω - runningMaximum X n ω = 1 := by
  have hS : walkPosition X n ω ≤ runningMaximum X n ω :=
    le_partialSups (fun k => walkPosition X k ω) n
  rw [runningMaximum_add_one, walkPosition_add_one]
  rcases hX n with h | h <;> rw [h] <;> omega

-- A walk with unit steps starting at zero cannot pass a positive level without visiting it.
private lemma exists_walkPosition_eq_of_le (hX : ∀ i, X i ω = 1 ∨ X i ω = -1) {a : ℤ}
    (ha : 0 < a) (j : ℕ) (hj : a ≤ walkPosition X j ω) : ∃ i ≤ j, walkPosition X i ω = a := by
  induction j with
  | zero => simp at hj; omega
  | succ j ih =>
    by_cases h : a ≤ walkPosition X j ω
    · obtain ⟨i, hi, hia⟩ := ih h
      exact ⟨i, hi.trans (Nat.le_succ j), hia⟩
    · refine ⟨j + 1, le_rfl, ?_⟩
      rw [walkPosition_add_one] at hj ⊢
      rcases hX j with h' | h' <;> rw [h'] at hj ⊢ <;> omega

/-- **Passage time and maximum.** If every step $X_i(\omega)$ equals $1$ or $-1$, then for every
integer level $a \ge 1$ and every $n \ge 0$, the first passage time to $a$ is at most $n$ exactly
when the running maximum reaches $a$: $T_a(\omega) \le n \iff a \le M_n(\omega)$. The walk
cannot jump over the level.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
proof of the maximum-position distribution: "Note first that $Y_n \ge y$ if and only if $X_i = y$
for some $i \in \{0, 1, \ldots, n\}$." The form for a fixed outcome $\omega$, in terms of the
first passage time, is derived here. -/
theorem firstPassageTime_le_iff (hX : ∀ i, X i ω = 1 ∨ X i ω = -1) (a : {z : ℤ // 0 < z})
    (n : ℕ) : firstPassageTime X a ω ≤ n ↔ a.1 ≤ runningMaximum X n ω := by
  change hittingAfter (walkPosition X) {a.1} 0 ω ≤ (WithTop.some n) ↔ _
  rw [hittingAfter_le_iff]
  constructor
  · rintro ⟨j, hj, hja⟩
    exact (le_of_eq hja.symm).trans (le_partialSups_of_le (fun k => walkPosition X k ω) hj.2)
  · intro h
    obtain ⟨j, hj, hmax⟩ := exists_partialSups_eq (fun k => walkPosition X k ω) n
    obtain ⟨i, hi, hia⟩ := exists_walkPosition_eq_of_le hX a.2 j (h.trans hmax.le)
    exact ⟨i, ⟨Nat.zero_le i, hi.trans hj⟩, hia⟩

/-- **Stopping time.** Let $(\mathcal F_n)$ be a filtration on $\Omega$ such that each step
$X_i$ is $\mathcal F_{i+1}$-measurable; with the source's indexing, $\xi_1, \dots, \xi_n$ are
$\mathcal F_n$-measurable, as for the natural filtration $\sigma(\xi_1, \dots, \xi_n)$. Then for
every integer level $a \ge 1$, the first passage time $T_a$ is a stopping time for
$(\mathcal F_n)$. No assumption on the values of the steps is needed.

Derived here: each $S_n$ is $\mathcal F_n$-measurable, and the hitting time of a measurable set
by an adapted process is a stopping time (`MeasureTheory.Adapted.isStoppingTime_hittingAfter`). -/
theorem isStoppingTime_firstPassageTime {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
    (hX : ∀ i, Measurable[ℱ (i + 1)] (X i)) (a : {z : ℤ // 0 < z}) :
    IsStoppingTime ℱ (firstPassageTime X a) := by
  have hadapt : Adapted ℱ (walkPosition X) := fun n => by
    have h := Finset.measurable_sum (Finset.range n)
      (fun i hi => (hX i).mono (ℱ.mono (Finset.mem_range.1 hi)) le_rfl)
    exact h
  exact hadapt.isStoppingTime_hittingAfter (measurableSet_singleton _)

/-- **Finite passage times.** If every step $X_i(\omega)$ equals $1$ or $-1$, then for every
integer level $a \ge 1$, a finite value $T_a(\omega) = k$ of the first passage time satisfies
$a \le k$ and $k \equiv a \pmod 2$.

Derived here from `abs_walkPosition_le` and `walkPosition_modEq`, since $S_k(\omega) = a$. -/
theorem le_and_modEq_of_firstPassageTime_eq (hX : ∀ i, X i ω = 1 ∨ X i ω = -1)
    (a : {z : ℤ // 0 < z}) {k : ℕ} (hk : firstPassageTime X a ω = k) :
    a.1 ≤ k ∧ (k : ℤ) ≡ a.1 [ZMOD 2] := by
  have hk' : hittingAfter (walkPosition X) {a.1} 0 ω = WithTop.some k := hk
  have hle : hittingAfter (walkPosition X) {a.1} 0 ω ≤ WithTop.some k := hk'.le
  rw [hittingAfter_le_iff] at hle
  obtain ⟨j, hj, hja⟩ := hle
  have hjk : j = k := by
    by_contra hne
    have hlt : hittingAfter (walkPosition X) {a.1} 0 ω ≤ WithTop.some j := by
      rw [hittingAfter_le_iff]
      exact ⟨j, ⟨Nat.zero_le j, le_rfl⟩, hja⟩
    rw [hk'] at hlt
    have := hj.2
    exact hne (le_antisymm this (by exact_mod_cast hlt))
  subst hjk
  have hval : walkPosition X j ω = a.1 := hja
  refine ⟨?_, ?_⟩
  · rw [← hval]
    exact (le_abs_self _).trans (abs_walkPosition_le hX j)
  · rw [← hval]
    exact (walkPosition_modEq hX j).symm

end ProbabilityTheory.SimpleRandomWalkMaximum
