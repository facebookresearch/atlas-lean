/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLUCB.Basic
public import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder

/-!
# The KL-UCB policy

KL-UCB (A. Garivier and O. Cappé, COLT 2011, Algorithm 1) plays each arm once, then, at each time
$t$, an arm maximizing the upper confidence bound
$\max\{q\in[0,1] : N\,d(\hat p,q)\le\log t+3\log\log t\}$, where $N$ is the number of plays of the
arm, $\hat p$ the mean of its rewards and $d$ the Bernoulli relative entropy. This module writes it
as a deterministic policy of the canonical stochastic bandit model (`Bandit.Policy`) for rewards
in $\{0,1\}$, reading $\hat p$ as the fraction of the arm's rewards equal to $1$.

## Main definitions

* `klIndex p s b`: the supremum of the `q` with `s * d(p, q) ≤ max b 0`.
* `historyHits i h`, `historyRate i h`: the number of rounds of the history `h` in which arm `i` is
  played with reward `1`, and its fraction of the plays of `i`.
* `klArm h`: the arm KL-UCB plays after `h`; `klucb`: the policy; `klRun x n`: its history of
  `n` rounds on the reward stacks `x`.

## Main statements

* `le_klIndex`, `le_klIndex_of`, `klIndex_le_of_forall`: the index is at least `p` and at
  least every `q` within the budget.
* `le_klIndex_iff`, `klIndex_lt_iff`, `mul_binaryRelativeEntropy_klIndex_le`: for `p ≤ q`,
  `q ≤ klIndex p s b` exactly when `s * d(p, q) ≤ max b 0`, and the supremum is attained.
* `klIndex_one`, `klIndex_zero_samples`, `klIndex_lt_one`: the endpoint cases.
* `measurable_klArm`: the arm is a measurable function of the history.
* `historyRate_detRun`: on the stacks `x`, the success rate of arm `i` in the run of a
  deterministic policy is `stackRate i s x`, where `s` is the pull count of `i`.
* `klArm_klRun_of_lt`, `pullCount_klRun_of_le`, `one_le_pullCount_klRun`: the first `k` rounds
  play the arms `0, …, k - 1` once each, and every arm is played at least once from then on.
* `klIndex_le_klArm_of_le`, `klIndex_le_klArm`: from round `k` on, or once every arm has been
  played, the arm played has the largest index.

## Conventions

Arms and rounds are counted from `0`, as in `Bandit.History`: the arm chosen after a history of
`t` rounds is played at the source's time `t + 1`, with budget `budget (t + 1)`. Ties are broken
toward the least arm.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory
open scoped ENNReal unitInterval

namespace Cslib.MachineLearning.KLUCB

variable {k : ℕ}

/-! ### The upper confidence bound -/

/-- **KL-UCB upper confidence bound.** For $p,q\in[0,1]$ let
$d(p,q)=p\log\frac pq+(1-p)\log\frac{1-p}{1-q}$ be the relative entropy of the Bernoulli law of
parameter $p$ with respect to that of parameter $q$, in nats, with $0\log\frac0x=0$ and
$d(p,q)=\infty$ when $q=0<p$ or $p<q=1$. For $p\in[0,1]$, a number of samples $s\in\mathbb N$ and a
real budget $b$, the value is the supremum of the $q\in[0,1]$ with $s\,d(p,q)\le\max(b,0)$, where
$0\cdot\infty=0$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362, and Algorithm 1,
line 6, p. 363 (the upper confidence bound
$\max\{q\in\Theta : N[a]\,d(S[a]/N[a],q)\le\log(t)+c\log(\log(t))\}$, with $\Theta=[0,1]$); the
positive part of the budget, which changes the set only for a negative budget, is introduced here.

In Lean, $d(p,q)$ is `MathlibExt.InformationTheory.binaryRelativeEntropy p q`, valued in `ℝ≥0∞`, the
bound is `ENNReal.ofReal b`, and the supremum is taken in the complete lattice `unitInterval`. -/
noncomputable def klIndex (p : unitInterval) (s : ℕ) (b : ℝ) : unitInterval :=
  sSup {q : unitInterval | (s : ℝ≥0∞) * binaryRelativeEntropy p q ≤ ENNReal.ofReal b}

/-- **A point within the budget is at most the KL-UCB upper confidence bound.** For $p,q\in[0,1]$,
$s\in\mathbb N$ and a real $b$, where $d(p,q)$ is the relative entropy of the Bernoulli law of
parameter $p$ with respect to that of parameter $q$, in nats, with $0\log\frac0x=0$ and
$d(p,q)=\infty$ when $q=0<p$ or $p<q=1$, and $0\cdot\infty=0$: if $s\,d(p,q)\le\max(b,0)$, then $q$
is at most the KL-UCB upper confidence bound of $p$ with $s$ samples and budget $b$ (`klIndex`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the upper
confidence bound is the largest $q$ within the budget); the statement for the supremum is proved
here. -/
theorem le_klIndex_of {p q : unitInterval} {s : ℕ} {b : ℝ}
    (h : (s : ℝ≥0∞) * binaryRelativeEntropy p q ≤ ENNReal.ofReal b) : q ≤ klIndex p s b :=
  le_sSup h

/-- **The KL-UCB upper confidence bound is at least the mean.** For $p\in[0,1]$, $s\in\mathbb N$ and
a real budget $b$, the KL-UCB upper confidence bound of $p$ with $s$ samples and budget $b$
(`klIndex`) is at least $p$, whatever the sign of $b$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the bound is a
maximum over a set that contains $p$, since $d(p,p)=0$); the statement is proved here. -/
theorem le_klIndex (p : unitInterval) (s : ℕ) (b : ℝ) : p ≤ klIndex p s b :=
  le_klIndex_of (by
    rw [(binaryRelativeEntropy_eq_zero_iff p p).2 rfl, mul_zero]
    exact zero_le)

/-- **Bounding the KL-UCB upper confidence bound from above.** For $p,q\in[0,1]$, $s\in\mathbb N$
and a real $b$, where $d(p,q)$ is the relative entropy of the Bernoulli law of parameter $p$ with
respect to that of parameter $q$, in nats, with $0\log\frac0x=0$ and $d(p,q)=\infty$ when $q=0<p$ or
$p<q=1$, and $0\cdot\infty=0$: if every $q'\in[0,1]$ with $s\,d(p,q')\le\max(b,0)$ satisfies
$q'\le q$, then the KL-UCB upper confidence bound of $p$ with $s$ samples and budget $b$ (`klIndex`)
is at most $q$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the bound is the
largest $q$ within the budget); the statement for the supremum is proved here. -/
theorem klIndex_le_of_forall {p q : unitInterval} {s : ℕ} {b : ℝ}
    (h : ∀ q' : unitInterval,
      (s : ℝ≥0∞) * binaryRelativeEntropy p q' ≤ ENNReal.ofReal b → q' ≤ q) :
    klIndex p s b ≤ q :=
  sSup_le h

/-- **Threshold of the KL-UCB upper confidence bound.** Let $p,q\in[0,1]$ with $p\le q$, let
$s\in\mathbb N$ and let $b$ be real, where $d(p,q)$ is the relative entropy of the Bernoulli law of
parameter $p$ with respect to that of parameter $q$, in nats, with $0\log\frac0x=0$ and
$d(p,q)=\infty$ when $q=0<p$ or $p<q=1$, and $0\cdot\infty=0$. Then $q$ is at most the KL-UCB upper
confidence bound of $p$ with $s$ samples and budget $b$ (`klIndex`) if and only if
$s\,d(p,q)\le\max(b,0)$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the upper
confidence bound is a maximum, and $q\mapsto d(p,q)$ is increasing on $[p,1]$); the source does not
state this equivalence, which is proved here. -/
theorem le_klIndex_iff {p q : unitInterval} {s : ℕ} {b : ℝ} (hpq : p ≤ q) :
    q ≤ klIndex p s b ↔ (s : ℝ≥0∞) * binaryRelativeEntropy p q ≤ ENNReal.ofReal b :=
  le_sSup_mul_binaryRelativeEntropy_le_iff (ENNReal.natCast_ne_top s) hpq

/-- **Above the KL-UCB upper confidence bound.** Let $p,q\in[0,1]$ with $p\le q$, let
$s\in\mathbb N$ and let $b$ be real, where $d(p,q)$ is the relative entropy of the Bernoulli law of
parameter $p$ with respect to that of parameter $q$, in nats, with $0\log\frac0x=0$ and
$d(p,q)=\infty$ when $q=0<p$ or $p<q=1$, and $0\cdot\infty=0$. Then the KL-UCB upper confidence
bound of $p$ with $s$ samples and budget $b$ (`klIndex`) is less than $q$ if and only if
$s\,d(p,q)>\max(b,0)$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the upper
confidence bound is a maximum, and $q\mapsto d(p,q)$ is increasing on $[p,1]$); the source does not
state this equivalence, which is proved here. -/
theorem klIndex_lt_iff {p q : unitInterval} {s : ℕ} {b : ℝ} (hpq : p ≤ q) :
    klIndex p s b < q ↔ ENNReal.ofReal b < (s : ℝ≥0∞) * binaryRelativeEntropy p q := by
  rw [← not_le, le_klIndex_iff hpq, not_le]

/-- **The KL-UCB upper confidence bound is attained.** For $p\in[0,1]$, $s\in\mathbb N$ and a real
budget $b$, where $d(p,q)$ is the relative entropy of the Bernoulli law of parameter $p$ with
respect to that of parameter $q$, in nats, with $0\log\frac0x=0$ and $d(p,q)=\infty$ when $q=0<p$ or
$p<q=1$, and $0\cdot\infty=0$, the KL-UCB upper confidence bound $u$ of $p$ with $s$ samples and
budget $b$ (`klIndex`) satisfies $s\,d(p,u)\le\max(b,0)$: the supremum is a maximum.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362, and Algorithm 1,
line 6, p. 363 (define the upper confidence bound as a maximum); the attainment is proved here.

In Lean, $d(p,u)$ is `binaryRelativeEntropy p (klIndex p s b)` and the bound is `ENNReal.ofReal b`.
-/
theorem mul_binaryRelativeEntropy_klIndex_le (p : unitInterval) (s : ℕ) (b : ℝ) :
    (s : ℝ≥0∞) * binaryRelativeEntropy p (klIndex p s b) ≤ ENNReal.ofReal b :=
  (le_klIndex_iff (le_klIndex p s b)).1 le_rfl

/-- **The KL-UCB upper confidence bound is below $1$ after a failure.** Let $p\in[0,1)$, let
$s\ge 1$ be a number of samples and let $b$ be a real budget. Then the KL-UCB upper confidence bound
of $p$ with $s$ samples and budget $b$ (`klIndex`) is less than $1$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (sets
$x\log\frac x0=+\infty$ for $x>0$, so that $d(p,1)=\infty$ for $p<1$); the statement is proved here.
-/
theorem klIndex_lt_one {p : unitInterval} {s : ℕ} (b : ℝ) (hp : p ≠ 1) (hs : s ≠ 0) :
    klIndex p s b < 1 := by
  refine (klIndex_lt_iff (Subtype.coe_le_coe.1 p.2.2)).2 ?_
  have htop : binaryRelativeEntropy p 1 = ∞ :=
    (binaryRelativeEntropy_eq_top_iff p 1).2 (Or.inr ⟨rfl, hp⟩)
  rw [htop, ENNReal.mul_top (by exact_mod_cast hs)]
  exact ENNReal.ofReal_lt_top

/-- **The KL-UCB upper confidence bound of the mean $1$.** For $s\in\mathbb N$ and a real budget
$b$, the KL-UCB upper confidence bound of $1$ with $s$ samples and budget $b$ (`klIndex`) is $1$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the bound lies in
$\Theta=[0,1]$ and is at least the mean); the statement is proved here. -/
theorem klIndex_one (s : ℕ) (b : ℝ) : klIndex 1 s b = 1 :=
  le_antisymm (Subtype.coe_le_coe.1 (klIndex 1 s b).2.2) (le_klIndex 1 s b)

/-- **The KL-UCB upper confidence bound with no sample.** For $p\in[0,1]$ and a real budget $b$, the
KL-UCB upper confidence bound of $p$ with $0$ samples and budget $b$ (`klIndex`) is $1$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362, and Algorithm 1,
p. 363 (the bound is computed only after each arm has been played once); the value for $0$ samples,
where $0\cdot\infty=0$ puts every $q$ within the budget, is introduced here. -/
theorem klIndex_zero_samples (p : unitInterval) (b : ℝ) : klIndex p 0 b = 1 :=
  le_antisymm (Subtype.coe_le_coe.1 (klIndex p 0 b).2.2) (le_klIndex_of (by simp))

/-! ### Counts read off a history -/

/-- **Successes of an arm in a history.** Let $k\ge 1$, let $h$ be a history of $t$ rounds of a
$k$-armed bandit, with arms in $\{0,\dots,k-1\}$, and let $i$ be an arm. The value is the number of
rounds of $h$ in which arm $i$ is played and the reward is $1$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the sum $S_a(t)$
of the rewards of arm $a$); for rewards in $\{0,1\}$ it is the number of rewards equal to $1$, and
counting the rewards equal to $1$ for every history is introduced here. -/
noncomputable def historyHits {t : ℕ} (i : Fin k) (h : History k t) : ℕ :=
  #{s | (h s).1 = i ∧ (h s).2 = 1}

private theorem historyHits_eq_sum {t : ℕ} (i : Fin k) (h : History k t) :
    historyHits i h = ∑ s, if (h s).1 = i ∧ (h s).2 = 1 then 1 else 0 :=
  card_filter _ _

/-- **Successes are at most plays.** Let $k\ge 1$, let $h$ be a history of $t$ rounds of a $k$-armed
bandit and let $i$ be an arm. The number of rounds of $h$ in which arm $i$ is played with reward $1$
(`historyHits`) is at most the number of rounds in which arm $i$ is played (`pullCount`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the counts
$N_a(t)$ and the sums $S_a(t)$, with $S_a(t)\le N_a(t)$ for rewards in $[0,1]$); the statement for
the successes is proved here. -/
theorem historyHits_le_pullCount {t : ℕ} (i : Fin k) (h : History k t) :
    historyHits i h ≤ pullCount i h :=
  card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hs.1

/-- **Successes after one more round.** Let $k\ge 1$, let $h$ be a history of $t$ rounds of a
$k$-armed bandit, let $i$ and $a$ be arms and let $y$ be real. Appending a round that plays arm $a$
with reward $y$ to $h$ adds $1$ to the number of rounds in which arm $i$ is played with reward $1$
(`historyHits`) if $a=i$ and $y=1$, and $0$ otherwise.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, lines 7–9, p. 363
(updates the reward sum $S[a]$ of the arm played); the statement for the successes is proved here.

In Lean, the appended history is `Fin.snoc h (a, y)`. -/
theorem historyHits_snoc {t : ℕ} (i : Fin k) (h : History k t) (a : Fin k) (y : ℝ) :
    historyHits i (Fin.snoc h (a, y) : History k (t + 1)) =
      historyHits i h + if a = i ∧ y = 1 then 1 else 0 := by
  rw [historyHits_eq_sum, historyHits_eq_sum, Fin.sum_univ_castSucc]
  simp

/-- **Successes are measurable.** Let $k\ge 1$, let $t\ge 0$ and let $i$ be an arm. The number of
rounds of a history of $t$ rounds in which arm $i$ is played with reward $1$ (`historyHits`) is a
measurable function of the history, for the σ-algebra of the histories (`History`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the observations
up to time $t$); the source does not state measurability, which is proved here. -/
theorem measurable_historyHits {t : ℕ} (i : Fin k) :
    Measurable (historyHits i : History k t → ℕ) := by
  rw [show (historyHits i : History k t → ℕ) =
      fun h ↦ ∑ s, if (h s).1 = i ∧ (h s).2 = 1 then 1 else 0 from funext (historyHits_eq_sum i)]
  exact Finset.measurable_sum _ fun s _ ↦ Measurable.ite
    (((measurable_pi_apply s).fst (measurableSet_singleton i)).inter
      ((measurable_pi_apply s).snd (measurableSet_singleton 1)))
    measurable_const measurable_const

/-- **Successes on reward stacks.** Let $k\ge 1$, let $f$ be a deterministic choice of an arm after
each history, let $x=(x_{m,i})$ be reward stacks, $x_{m,i}$ being the reward of the $(m+1)$-th play
of arm $i$, and let $n\ge 0$. In the history of the first $n$ rounds of $f$ on the stacks $x$, in
which each round receives the next unused entry of the chosen arm's stack, the number of rounds in
which arm $i$ is played with reward $1$ (`historyHits`) is the number of entries equal to $1$ among
the first $T_i$ entries of arm $i$'s stack, where $T_i$ is the number of plays of arm $i$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the reward of time
$t$ is $X_t=X_{A_t,N_{A_t}(t)}$, and $S_a(t)=\sum_{s\le N_a(t)}X_{a,s}$); the statement for the
successes is proved here.

In Lean, the history is `detRun f x n`, $T_i$ is `pullCount i (detRun f x n)`, and the count of
stack entries is `stackHits`. -/
theorem historyHits_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (i : Fin k) :
    ∀ n, historyHits i (detRun f x n) = stackHits i (pullCount i (detRun f x n)) x
  | 0 => by simp [historyHits, stackHits, pullCount]
  | n + 1 => by
    rw [detRun_succ, historyHits_snoc, pullCount_snoc, historyHits_detRun f x i n]
    by_cases ha : f n (detRun f x n) = i
    · subst ha
      simp [stackHits_succ]
    · simp [ha]

/-- **Empirical success rate of an arm in a history.** Let $k\ge 1$, let $h$ be a history of $t$
rounds of a $k$-armed bandit, with arms in $\{0,\dots,k-1\}$, and let $i$ be an arm. Let $N_i$ be
the number of rounds of $h$ in which arm $i$ is played and $H_i$ the number of those with reward
$1$. The value is $H_i/N_i$, and $0$ when $N_i=0$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362, and Algorithm 1,
line 6, p. 363 (the mean reward $S[a]/N[a]$ of an arm); for rewards in $\{0,1\}$ it is $H_i/N_i$,
and the fraction of rewards equal to $1$ for every history, with the value $0$ for an arm never
played, is introduced here.

In Lean, $N_i$ is `pullCount i h`, $H_i$ is `historyHits i h`, and the value is `ofCounts`. -/
noncomputable def historyRate {t : ℕ} (i : Fin k) (h : History k t) : unitInterval :=
  ofCounts (historyHits i h) (pullCount i h)

/-- **Empirical success rate on reward stacks.** Let $k\ge 1$, let $f$ be a deterministic choice of
an arm after each history, let $x=(x_{m,i})$ be reward stacks, $x_{m,i}$ being the reward of the
$(m+1)$-th play of arm $i$, and let $n\ge 0$. In the history of the first $n$ rounds of $f$ on the
stacks $x$, the success rate of arm $i$ (`historyRate`) is the fraction of entries equal to $1$
among the first $T_i$ entries of arm $i$'s stack (`stackRate`), where $T_i$ is the number of plays
of arm $i$; both are $0$ when $T_i=0$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the reward of time
$t$ is $X_t=X_{A_t,N_{A_t}(t)}$, and the mean reward of arm $a$ is $S_a(t)/N_a(t)$ with
$S_a(t)=\sum_{s\le N_a(t)}X_{a,s}$); the statement for the success rate is proved here.

In Lean, the history is `detRun f x n` and $T_i$ is `pullCount i (detRun f x n)`. -/
theorem historyRate_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (i : Fin k)
    (n : ℕ) : historyRate i (detRun f x n) = stackRate i (pullCount i (detRun f x n)) x := by
  rw [historyRate, historyHits_detRun]
  rfl

/-! ### The arm -/

/-- **Arm chosen by KL-UCB.** Let $k\ge 1$ and let $h$ be a history of $t$ rounds of a $k$-armed
bandit, with arms in $\{0,\dots,k-1\}$. If $t<k$, the arm chosen after $h$ is the arm $t$. If
$t\ge k$, it is the least arm $i$ for which the KL-UCB upper confidence bound (`klIndex`) of the
success rate $\hat p_i$ of arm $i$ in $h$ (`historyRate`), with $N_i$ samples and budget
$f(t+1)=\log(t+1)+3\log(\log(t+1))$ (`budget`), is largest, where $N_i$ is the number of rounds of
$h$ in which arm $i$ is played.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, p. 363, with $c=3$ as in
Theorems 1 and 2, p. 363 (plays each arm once at the times $1,\dots,K$, then an arm of largest index
at each later time); the source allows any maximizer in case of a tie (Section 2, pp. 362–363), and
the choice of the least maximizer is introduced here.

In Lean, rounds are counted from `0`: applied to a history of $t$ rounds, `klArm h` chooses the arm
of the source's time $t+1$, and the least maximizer is the first maximizer in the list
`0, 1, …, k - 1` (`List.argmax`). -/
noncomputable def klArm [NeZero k] {t : ℕ} (h : History k t) : Fin k :=
  if ht : t < k then ⟨t, ht⟩ else ((List.finRange k).argmax fun i ↦
    klIndex (historyRate i h) (pullCount i h) (budget (t + 1))).getD 0

/-- **KL-UCB in the first rounds.** Let $k\ge 1$ and let $h$ be a history of $t<k$ rounds of a
$k$-armed bandit, with arms in $\{0,\dots,k-1\}$. The arm chosen by KL-UCB after $h$ (`klArm`) is
the arm $t$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, lines 1–4, p. 363 (plays
the arm $t$ at each time $t\le K$, arms numbered from $1$); the statement is proved here. -/
theorem klArm_of_lt [NeZero k] {t : ℕ} (h : History k t) (ht : t < k) : klArm h = ⟨t, ht⟩ :=
  dite_eq_left ht

/-- **KL-UCB after the first rounds.** Let $k\ge 1$ and let $h$ be a history of $t\ge k$ rounds of a
$k$-armed bandit, with arms in $\{0,\dots,k-1\}$. The arm chosen by KL-UCB after $h$ (`klArm`) is
the first maximizer, in the order $0,1,\dots,k-1$, of the KL-UCB upper confidence bound (`klIndex`)
of the success rate of each arm in $h$ (`historyRate`), with its number of plays as the number of
samples and budget $\log(t+1)+3\log(\log(t+1))$ (`budget`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, lines 5–6, p. 363 (plays
an arm of largest index at each time $t\ge K+1$); the first maximizer is introduced here.

In Lean, the first maximizer is `List.argmax` over `List.finRange k`. -/
theorem klArm_of_le [NeZero k] {t : ℕ} (h : History k t) (ht : k ≤ t) :
    klArm h = ((List.finRange k).argmax fun i ↦
      klIndex (historyRate i h) (pullCount i h) (budget (t + 1))).getD 0 :=
  dite_eq_right (Nat.not_lt.2 ht)

/-- **KL-UCB plays an arm of largest index.** Let $k\ge 1$ and let $h$ be a history of $t\ge k$
rounds of a $k$-armed bandit, with arms in $\{0,\dots,k-1\}$. For every arm $j$, the KL-UCB upper
confidence bound (`klIndex`) of the success rate of arm $j$ in $h$ (`historyRate`), with its number
of plays as the number of samples and budget $\log(t+1)+3\log(\log(t+1))$ (`budget`), is at most
that of the arm chosen by KL-UCB after $h$ (`klArm`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, line 6, p. 363 (chooses
an arm of largest index); the statement is proved here. -/
theorem klIndex_le_klArm_of_le [NeZero k] {t : ℕ} (h : History k t) (ht : k ≤ t) (j : Fin k) :
    klIndex (historyRate j h) (pullCount j h) (budget (t + 1)) ≤
      klIndex (historyRate (klArm h) h) (pullCount (klArm h) h) (budget (t + 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, (List.finRange k).argmax (fun i ↦
      klIndex (historyRate i h) (pullCount i h) (budget (t + 1))) = some m := by
    refine Option.ne_none_iff_exists'.mp fun h' ↦ ?_
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'
  rw [klArm_of_le h ht, hm, Option.getD_some]
  exact List.le_of_mem_argmax (List.mem_finRange j) hm

/-- **KL-UCB plays an arm of largest index once every arm has been played.** Let $k\ge 1$ and let
$h$ be a history of $t$ rounds of a $k$-armed bandit, with arms in $\{0,\dots,k-1\}$, in which every
arm is played at least once. For every arm $j$, the KL-UCB upper confidence bound (`klIndex`) of the
success rate of arm $j$ in $h$ (`historyRate`), with its number of plays as the number of samples
and budget $\log(t+1)+3\log(\log(t+1))$ (`budget`), is at most that of the arm chosen by KL-UCB
after $h$ (`klArm`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, lines 5–6, p. 363 (after
each arm has been played once, chooses an arm of largest index); the statement is proved here. -/
theorem klIndex_le_klArm [NeZero k] {t : ℕ} (h : History k t) (hpos : ∀ i, 0 < pullCount i h)
    (j : Fin k) :
    klIndex (historyRate j h) (pullCount j h) (budget (t + 1)) ≤
      klIndex (historyRate (klArm h) h) (pullCount (klArm h) h) (budget (t + 1)) := by
  refine klIndex_le_klArm_of_le h ?_ j
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i, pullCount i h := Finset.sum_le_sum fun i _ ↦ hpos i
    _ = t := sum_pullCount h

/- The arm chosen after a history is a function of the success and play counts of the arms. -/
private noncomputable def armOfCounts [NeZero k] (t : ℕ) (v : Fin k → ℕ × ℕ) : Fin k :=
  if ht : t < k then ⟨t, ht⟩ else ((List.finRange k).argmax fun i ↦
    klIndex (ofCounts (v i).1 (v i).2) (v i).2 (budget (t + 1))).getD 0

/-- **The arm chosen by KL-UCB is measurable.** Let $k\ge 1$ and $t\ge 0$. The arm chosen by KL-UCB
(`klArm`) after a history of $t$ rounds is a measurable function of the history, for the σ-algebra
of the histories (`History`) and the discrete σ-algebra on the arms.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, p. 363 (the arm depends
on the history through the numbers of plays and the reward sums of the arms); the source does not
state measurability, which is proved here. -/
theorem measurable_klArm [NeZero k] (t : ℕ) : Measurable (klArm : History k t → Fin k) := by
  have h : (klArm : History k t → Fin k) =
      armOfCounts t ∘ fun h i ↦ (historyHits i h, pullCount i h) := rfl
  rw [h]
  exact (measurable_of_countable _).comp
    (measurable_pi_iff.2 fun i ↦ (measurable_historyHits i).prodMk (measurable_pullCount i))

/-- **KL-UCB.** Let $k\ge 1$. KL-UCB is the policy (`Policy`) $\pi=(\pi_t)_{t\ge 1}$ for which
$\pi_t$ maps a history $h$ of $t-1$ rounds to the probability measure on the arms that puts mass $1$
on the arm chosen by KL-UCB after $h$ (`klArm`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, p. 363, with $c=3$ as in
Theorems 1 and 2, p. 363; the source states it as an algorithm with a horizon $n$, and its form as a
policy over all rounds is introduced here.

In Lean, rounds are counted from `0`: the kernel `klucb.kernel t` maps a history `h` of `t` rounds
to the point mass at `klArm h`, and it is the text's $\pi_{t+1}$. -/
noncomputable def klucb [NeZero k] : Policy k where
  kernel t := Kernel.deterministic klArm (measurable_klArm t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_klArm t)

/-- **Kernels of KL-UCB.** Let $k\ge 1$ and $t\ge 0$. The kernel of KL-UCB (`klucb`) at the round
after a history of $t$ rounds maps each history $h$ to the point mass at the arm chosen by KL-UCB
after $h$ (`klArm`).

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, p. 363 (a deterministic
choice of arm at each time); the statement is proved here.

In Lean, the point masses are `Kernel.deterministic klArm`. -/
theorem klucb_kernel [NeZero k] (t : ℕ) :
    (klucb (k := k)).kernel t = Kernel.deterministic klArm (measurable_klArm t) :=
  rfl

/-! ### The run on reward stacks -/

/-- **Run of KL-UCB on reward stacks.** Let $k\ge 1$ and let $x=(x_{m,i})$ be reward stacks,
$x_{m,i}$ being the reward of the $(m+1)$-th play of arm $i\in\{0,\dots,k-1\}$. The value is the
history of the first $n$ rounds in which each round plays the arm chosen by KL-UCB (`klArm`) after
the history of the earlier rounds and receives the next unused entry of that arm's stack.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (draws the rewards
of each arm from its own sequence, the reward of time $t$ being $X_{A_t,N_{A_t}(t)}$), and Algorithm
1, p. 363.

In Lean, rounds are counted from `0` and the run is `detRun` of `klArm`. -/
noncomputable def klRun [NeZero k] (x : ℕ → Fin k → ℝ) (n : ℕ) : History k n :=
  detRun (fun _ h ↦ klArm h) x n

/-- **One more round of KL-UCB on reward stacks.** Let $k\ge 1$, let $x=(x_{m,i})$ be reward stacks
and let $t\ge 0$. The history of the first $t+1$ rounds of KL-UCB on $x$ (`klRun`) is that of the
first $t$ rounds followed by the round that plays the arm $a$ chosen by KL-UCB after them (`klArm`)
with reward $x_{T,a}$, where $T$ is the number of plays of $a$ in the first $t$ rounds.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2, p. 362 (the reward of time
$t$ is $X_{A_t,N_{A_t}(t)}$), and Algorithm 1, lines 6–9, p. 363; the statement is proved here.

In Lean, the appended history is `Fin.snoc` and $T$ is `pullCount`. -/
theorem klRun_succ [NeZero k] (x : ℕ → Fin k → ℝ) (t : ℕ) :
    klRun x (t + 1) = Fin.snoc (klRun x t) (klArm (klRun x t),
      x (pullCount (klArm (klRun x t)) (klRun x t)) (klArm (klRun x t))) :=
  rfl

/-- **First rounds of KL-UCB on reward stacks.** Let $k\ge 1$, let $x=(x_{m,i})$ be reward stacks
and let $t<k$. The arm chosen by KL-UCB (`klArm`) after the first $t$ rounds of KL-UCB on $x$
(`klRun`) is the arm $t$.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, lines 1–4, p. 363 (plays
the arm $t$ at each time $t\le K$, arms numbered from $1$); the statement is proved here. -/
theorem klArm_klRun_of_lt [NeZero k] (x : ℕ → Fin k → ℝ) {t : ℕ} (ht : t < k) :
    klArm (klRun x t) = ⟨t, ht⟩ :=
  klArm_of_lt _ ht

/-- **Plays in the first rounds of KL-UCB.** Let $k\ge 1$, let $x=(x_{m,i})$ be reward stacks, let
$i$ be an arm and let $n\le k$. In the first $n$ rounds of KL-UCB on $x$ (`klRun`), arm $i$ is
played once if $i<n$ and not at all otherwise.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, lines 1–4, p. 363 (sets
$N[t]=1$ for each arm $t\le K$); the statement is proved here. -/
theorem pullCount_klRun_of_le [NeZero k] (x : ℕ → Fin k → ℝ) (i : Fin k) :
    ∀ n ≤ k, pullCount i (klRun x n) = if (i : ℕ) < n then 1 else 0
  | 0, _ => by simp [pullCount]
  | n + 1, hn => by
    rw [klRun_succ, pullCount_snoc, klArm_klRun_of_lt x (Nat.lt_of_succ_le hn),
      pullCount_klRun_of_le x i n (Nat.le_of_succ_le hn)]
    by_cases hi : (i : ℕ) = n
    · have : (⟨n, Nat.lt_of_succ_le hn⟩ : Fin k) = i := Fin.ext hi.symm
      simp [this, hi]
    · have : (⟨n, Nat.lt_of_succ_le hn⟩ : Fin k) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
      simp only [this, ite_false, add_zero]
      by_cases hlt : (i : ℕ) < n
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have : ¬ (i : ℕ) < n + 1 := by omega
        simp [hlt, this]

/-- **Every arm is played once KL-UCB has started.** Let $k\ge 1$, let $x=(x_{m,i})$ be reward
stacks, let $i$ be an arm and let $n\ge k$. In the first $n$ rounds of KL-UCB on $x$ (`klRun`), arm
$i$ is played at least once.

Source: A. Garivier and O. Cappé, “The KL-UCB algorithm for bounded stochastic bandits and beyond”,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, lines 1–4, p. 363 (plays
each arm once at the times $1,\dots,K$); the statement is proved here. -/
theorem one_le_pullCount_klRun [NeZero k] (x : ℕ → Fin k → ℝ) (i : Fin k) {n : ℕ}
    (hn : k ≤ n) : 1 ≤ pullCount i (klRun x n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [pullCount_klRun_of_le x i k le_rfl, ite_eq_left i.isLt]
  | succ n _ ih =>
    rw [klRun_succ, pullCount_snoc]
    exact ih.trans (Nat.le_add_right _ _)

end Cslib.MachineLearning.KLUCB
