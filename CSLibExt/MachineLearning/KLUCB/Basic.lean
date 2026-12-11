/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bernoulli observations for KL-UCB

A success pays one and a failure pays zero. The stack quantities use the observations of one arm in
the order in which they would be read if the arm were selected repeatedly.

## Main definitions

* `bernoulliBandit`: the bandit whose arm $i$ pays $1$ with probability $p_i$ and $0$ otherwise.
* `maxProb`: the largest success probability.
* `ofCounts`, `stackHits`, `stackRate`: success counts and empirical success rates on the first
  $s$ rewards of an arm's reward stack.
* `budget`: the exploration budget $\log t + 3 \log \log t$ of KL-UCB.

## Main statements

* `maxMean_bernoulliBandit`: the largest mean of the Bernoulli bandit is `maxProb`.
* `coe_stackRate_eq_empMean`: on binary rewards the empirical success rate is the empirical mean.
* `ae_binary_stack`: Bernoulli reward stacks are almost surely binary.
* `tendsto_budget_div_log`: `budget n` divided by $\log n$ tends to $1$.

## References

* A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
  Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
  <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>: §2, pp. 362–363;
  Algorithm 1, p. 363; Theorems 1 and 2, p. 363; Corollary 3, pp. 363–364; Remark 5, p. 364.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open Cslib.MachineLearning.Bandit

namespace Cslib.MachineLearning.KLUCB

variable {k : ℕ}

/-- **Bernoulli conversion bandit.** For $k$ arms with success probabilities
$p_0,\ldots,p_{k-1}\in[0,1]$, arm $i$ has the reward law on $\mathbb{R}$ that puts mass $p_i$ on
$1$ and mass $1-p_i$ on $0$. Endpoints are allowed, and for $k=0$ there are no laws.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): §2, p. 362
(the $K$-armed problem with independent rewards in $[0,1]$) and Corollary 3, pp. 363–364
(Bernoulli rewards). The source numbers the arms $1,\ldots,K$; here they are $0,\ldots,k-1$. -/
noncomputable def bernoulliBandit (p : Fin k → unitInterval) : StochasticBandit k where
  law i := bernoulliMeasure (1 : ℝ) 0 (p i)
  isProbabilityMeasure_law _ := inferInstance

/-- **Reward laws of the Bernoulli conversion bandit.** For success probabilities
$p_0,\ldots,p_{k-1}\in[0,1]$, the reward law of arm $i$ of the Bernoulli conversion bandit is
the law on $\mathbb{R}$ with mass $p_i$ on $1$ and mass $1-p_i$ on $0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Corollary 3, pp. 363–364.
The reward law here spells out the Bernoulli case on the real payoffs zero and one.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
@[simp] theorem law_bernoulliBandit (p : Fin k → unitInterval) (i : Fin k) :
    (bernoulliBandit p).law i = bernoulliMeasure (1 : ℝ) 0 (p i) := rfl

/-- **Mean reward of a Bernoulli arm.** For success probabilities $p_0,\ldots,p_{k-1}\in[0,1]$,
the mean reward of arm $i$ of the Bernoulli conversion bandit is $p_i$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): §2, p. 362
(the common expectation $\mu_a$ of the rewards of arm $a$) and Corollary 3, pp. 363–364
(Bernoulli rewards); the source does not state this identity separately. -/
@[simp] theorem mean_bernoulliBandit (p : Fin k → unitInterval) (i : Fin k) :
    (bernoulliBandit p).mean i = (p i : ℝ) := by
  change ∫ z, z ∂bernoulliMeasure (1 : ℝ) 0 (p i) = _
  rw [integral_bernoulliMeasure]
  simp

/-- **Largest Bernoulli success probability.** For $k\ge1$ arms with success probabilities
$p_0,\ldots,p_{k-1}\in[0,1]$, this is $\max_{0\le i<k}p_i$, with no uniqueness assumption.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Theorem 2,
p. 363 (the maximal expected reward $\mu_{a^*}$ of an optimal arm $a^*$). -/
noncomputable def maxProb [NeZero k] (p : Fin k → unitInterval) : unitInterval :=
  univ.sup' univ_nonempty p

/-- **Each success probability is at most the largest.** For $k\ge1$ and success probabilities
$p_0,\ldots,p_{k-1}\in[0,1]$, every arm $i$ has $p_i\le\max_{0\le j<k}p_j$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§3, Theorem 2, p. 363.
The maximum is the mean reward of an optimal arm, specialized to conversion probabilities.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem le_maxProb [NeZero k] (p : Fin k → unitInterval) (i : Fin k) : p i ≤ maxProb p :=
  le_sup' p (mem_univ i)

/-- **The largest success probability is attained.** For $k\ge1$ and success probabilities
$p_0,\ldots,p_{k-1}\in[0,1]$, some arm $i$ has $p_i=\max_{0\le j<k}p_j$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§3, Theorem 2, p. 363.
The source uses an optimal arm; here the maximum may be attained by several arms.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem exists_eq_maxProb [NeZero k] (p : Fin k → unitInterval) : ∃ i, p i = maxProb p := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty p
  exact ⟨i, hi.symm⟩

/-- **Largest mean of the Bernoulli conversion bandit.** For $k\ge1$ and success probabilities
$p_0,\ldots,p_{k-1}\in[0,1]$, the largest mean reward over the arms of the Bernoulli conversion
bandit is $\max_{0\le i<k}p_i$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Theorem 2,
p. 363 (the maximal expected reward $\mu_{a^*}$) and Corollary 3, pp. 363–364 (Bernoulli
rewards); the source does not state this identity separately. -/
@[simp] theorem maxMean_bernoulliBandit [NeZero k] (p : Fin k → unitInterval) :
    (bernoulliBandit p).maxMean = (maxProb p : ℝ) := by
  apply le_antisymm
  · exact sup'_le _ _ fun i _ ↦ (mean_bernoulliBandit p i).le.trans (le_maxProb p i)
  · obtain ⟨i, hi⟩ := exists_eq_maxProb p
    rw [← hi, ← mean_bernoulliBandit]
    exact (bernoulliBandit p).mean_le_maxMean i

/-- **Bernoulli rewards have finite means.** For success probabilities
$p_0,\ldots,p_{k-1}\in[0,1]$, the identity function on $\mathbb{R}$ is integrable for the reward
law of every arm of the Bernoulli conversion bandit.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and Corollary 3, pp. 363–364.
The source uses bounded rewards and their means. This is the integrability statement for
its Bernoulli case.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem hasFiniteMeans_bernoulliBandit (p : Fin k → unitInterval) :
    (bernoulliBandit p).HasFiniteMeans := fun i ↦ integrable_bernoulliMeasure _ _ (p i) _

/-- **Conversion rate from counts.** For a success count $m$ and a sample count $s$, the rate is
$\min(1,m/s)\in[0,1]$, with $m/0=0$. For $m\le s$ this is the sample fraction $m/s$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Algorithm 1,
p. 363 (the ratio $S[a]/N[a]$ of the reward sum of an arm to its number of draws, a sample
fraction for Bernoulli rewards). The source does not use a rate for $s=0$ or for $m>s$. -/
noncomputable def ofCounts (m s : ℕ) : unitInterval :=
  ⟨min 1 ((m : ℝ) / s), le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- **Conversion rate of consistent counts.** For natural numbers $m\le s$, the conversion rate
from counts is the real number $m/s$, which is $0$ when $s=0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Algorithm 1, p. 363.
The source uses the reward sum divided by the number of draws after initialization.
The zero-sample convention is part of this definition, not the algorithm in the source.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem coe_ofCounts {m s : ℕ} (h : m ≤ s) : (ofCounts m s : ℝ) = (m : ℝ) / s := by
  change min _ _ = _
  apply min_eq_right
  rcases s.eq_zero_or_pos with rfl | hs
  · simp
  · rw [div_le_iff₀ (by exact_mod_cast hs : (0 : ℝ) < s), one_mul]
    exact_mod_cast h

/-- **Number of conversions in an arm’s reward stack.** For a reward stack
$x=(x_{m,j})_{m\ge0,\,0\le j<k}$ of real numbers, an arm $i$ and $s\ge0$, this is the number of
indices $0\le m<s$ with $x_{m,i}=1$. No value other than $1$ counts as a conversion.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): §2, p. 362
(the reward sum $S_a(t)$ of the first $N_a(t)$ rewards $X_{a,1},X_{a,2},\ldots$ of arm $a$),
specialized to Bernoulli rewards. The source indexes the rewards from $1$; here from $0$. -/
noncomputable def stackHits (i : Fin k) (s : ℕ) (x : ℕ → Fin k → ℝ) : ℕ :=
  ((range s).filter fun m ↦ x m i = 1).card

/-- **Empirical conversion rate on a reward stack.** For a reward stack
$x=(x_{m,j})_{m\ge0,\,0\le j<k}$ of real numbers, an arm $i$ and $s\ge1$, this is the fraction
of the rewards $x_{0,i},\ldots,x_{s-1,i}$ that equal $1$; for $s=0$ it is $0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): §2, p. 362
(the reward sum $S_a(t)$ of the first $N_a(t)$ rewards of arm $a$) and Algorithm 1, p. 363 (the
ratio $S[a]/N[a]$), specialized to Bernoulli rewards. The source does not use a rate for no
samples. -/
noncomputable def stackRate (i : Fin k) (s : ℕ) (x : ℕ → Fin k → ℝ) : unitInterval :=
  ofCounts (stackHits i s x) s

/-- **Conversions are at most the observations.** For a reward stack
$x=(x_{m,j})_{m\ge0,\,0\le j<k}$ of real numbers, an arm $i$ and $s\ge0$, the number of indices
$0\le m<s$ with $x_{m,i}=1$ is at most $s$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and Algorithm 1, p. 363.
For Bernoulli observations, the source’s reward sum is a count of successes. Here only
entries equal to one are counted, even on stacks of arbitrary real numbers.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem stackHits_le (i : Fin k) (s : ℕ) (x : ℕ → Fin k → ℝ) : stackHits i s x ≤ s :=
  (card_filter_le _ _).trans_eq (card_range s)

/-- **Conversion count after one more observation.** For a reward stack
$x=(x_{m,j})_{m\ge0,\,0\le j<k}$ of real numbers, an arm $i$ and $s\ge0$, the number of indices
$0\le m<s+1$ with $x_{m,i}=1$ is the number of indices $0\le m<s$ with $x_{m,i}=1$, plus $1$ if
$x_{s,i}=1$ and plus $0$ otherwise.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and Algorithm 1, p. 363.
Adding the observed reward to an arm’s reward sum increments the conversion count
exactly on a success in the Bernoulli model.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem stackHits_succ (i : Fin k) (s : ℕ) (x : ℕ → Fin k → ℝ) :
    stackHits i (s + 1) x = stackHits i s x + if x s i = 1 then 1 else 0 := by
  classical
  by_cases h : x s i = 1 <;> simp [stackHits, range_add_one, filter_insert, h, Nat.add_comm]

/-- **The conversion count is measurable.** For an arm $i$ and $s\ge0$, the number of indices
$0\le m<s$ with $x_{m,i}=1$ is a measurable function of the reward stack
$x=(x_{m,j})_{m\ge0,\,0\le j<k}$, for the product of the Borel σ-algebras on the stacks and the
discrete σ-algebra on $\mathbb{N}$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362.
The source uses the reward sum from an arm-specific sequence. Its success-count
measurability on the product space is not stated in the source.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem measurable_stackHits (i : Fin k) : ∀ s, Measurable (stackHits i s)
  | 0 => by
    have h : stackHits i 0 = fun _ ↦ 0 := by funext x; simp [stackHits]
    rw [h]
    exact measurable_const
  | s + 1 => by
    simp only [show stackHits i (s + 1) = fun x ↦ stackHits i s x + if x s i = 1 then 1 else 0
      from funext (stackHits_succ i s)]
    exact (measurable_stackHits i s).add (Measurable.ite
      (((measurable_pi_apply i).comp (measurable_pi_apply s)) (measurableSet_singleton 1))
      measurable_const measurable_const)

/-- **The empirical conversion rate is measurable.** For an arm $i$ and $s\ge0$, the fraction of
the rewards $x_{0,i},\ldots,x_{s-1,i}$ that equal $1$ (and $0$ for $s=0$) is a measurable
function of the reward stack $x=(x_{m,j})_{m\ge0,\,0\le j<k}$, for the product of the Borel
σ-algebras on the stacks and the Borel σ-algebra on $[0,1]$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and Algorithm 1, p. 363.
The ratio of reward sum to draw count is the empirical conversion rate for binary
observations. The source does not state this measurability result.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem measurable_stackRate (i : Fin k) (s : ℕ) : Measurable (stackRate i s) :=
  (measurable_of_countable (fun m ↦ ofCounts m s)).comp (measurable_stackHits i s)

/-- **On binary rewards the empirical conversion rate is the empirical mean.** Let
$x=(x_{m,j})_{m\ge0,\,0\le j<k}$ be a reward stack of real numbers, $i$ an arm and $s\ge0$ such
that each of $x_{0,i},\ldots,x_{s-1,i}$ is $0$ or $1$. Then the fraction of them that equal $1$
is their empirical mean $\frac1s\sum_{m<s}x_{m,i}$; both are $0$ for $s=0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Algorithm 1,
p. 363 (the empirical mean $S[a]/N[a]$ of the rewards of an arm), specialized to binary rewards;
the source does not state this identity. -/
theorem coe_stackRate_eq_empMean (i : Fin k) (s : ℕ) (x : ℕ → Fin k → ℝ)
    (hx : ∀ m ∈ range s, x m i = 0 ∨ x m i = 1) :
    (stackRate i s x : ℝ) = UCB.empMean (fun m ↦ x m i) s := by
  rw [stackRate, coe_ofCounts (stackHits_le i s x), stackHits, natCast_card_filter, UCB.empMean]
  congr 1
  exact sum_congr rfl fun m hm ↦ by rcases hx m hm with hz | ho <;> simp [*]

/-- **Bernoulli reward stacks are binary.** Let $p_0,\ldots,p_{k-1}\in[0,1]$ and draw a reward
stack $x=(x_{m,j})_{m\ge0,\,0\le j<k}$ with independent entries, $x_{m,j}$ having the law on
$\mathbb{R}$ with mass $p_j$ on $1$ and mass $1-p_j$ on $0$. Almost surely every entry
$x_{m,j}$ is $0$ or $1$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and Corollary 3, pp. 363–364.
The source uses independent reward sequences and specializes to Bernoulli rewards.
This is their simultaneous support statement under the product law.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem ae_binary_stack (p : Fin k → unitInterval) :
    ∀ᵐ x ∂UCB.stackLaw (bernoulliBandit p), ∀ (m : ℕ) (i : Fin k), x m i = 0 ∨ x m i = 1 := by
  simp only [ae_all_iff]
  intro m i
  have hm : Measurable fun x : ℕ → Fin k → ℝ ↦ x m i :=
    (measurable_pi_apply i).comp (measurable_pi_apply m)
  have hb : ∀ᵐ y ∂(bernoulliBandit p).law i, y = 0 ∨ y = 1 := by
    rw [law_bernoulliBandit, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)).compl
      (by simp) (by simp)
  rw [← map_stack_apply (bernoulliBandit p) m i] at hb
  exact ae_of_ae_map hm.aemeasurable hb

/-- **Exploration budget of KL-UCB.** At the one-based decision time $t$, the exploration budget
is $\log t + 3\log(\log t)$, with natural logarithms. The formula is used at every natural number
$t$, with Lean's real logarithm, for which $\log 0=0$ and $\log x=\log|x|$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Algorithm 1,
line 6, p. 363 (the level $\log(t)+c\log(\log(t))$ at the decision times $t\ge K+1$), with
$c=3$ as in Theorems 1 and 2, p. 363. The source recommends $c=0$ in practice (§2, p. 362) and
allows every $c\ge3$ in those results (Remark 5, p. 364); here $c$ is fixed at $3$. -/
noncomputable def budget (t : ℕ) : ℝ := Real.log t + 3 * Real.log (Real.log t)

private theorem one_le_log_of_three_le {t : ℕ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (t : ℝ))).2
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  linarith [Real.exp_one_lt_d9]

/-- **The exploration budget dominates the logarithm.** For every natural number $t\ge3$,
$\log t\le\log t+3\log(\log t)$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Algorithm 1 and Theorem 2, p. 363.
The exploration level is that of the source with $c=3$; this comparison holds
from decision time three.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem log_le_budget {t : ℕ} (ht : 3 ≤ t) : Real.log t ≤ budget t := by
  have h := Real.log_nonneg (one_le_log_of_three_le ht)
  unfold budget
  linarith

/-- **The exploration budget is monotone.** For natural numbers $3\le t\le n$,
$\log t+3\log(\log t)\le\log n+3\log(\log n)$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Algorithm 1 and Theorem 2, p. 363.
The exploration level is that of the source with $c=3$. The statement here concerns
its monotonicity from decision time three.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem budget_mono {t n : ℕ} (ht : 3 ≤ t) (hn : t ≤ n) : budget t ≤ budget n := by
  have h : Real.log (t : ℝ) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have h' := Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le ht)) h
  unfold budget
  linarith

/-- **The exploration budget is asymptotically logarithmic.** As $n\to\infty$ through the
natural numbers, $(\log n+3\log(\log n))/\log n\to1$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Remark 5,
p. 364 (for every $\varepsilon>0$, $(1+\varepsilon)\log(t)\ge\log(t)+c\log(\log(t))$ once $t$
is large enough); the source does not state this limit. -/
theorem tendsto_budget_div_log : Tendsto (fun n : ℕ ↦ budget n / Real.log n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have h := (tendsto_const_nhds (x := 1)).add (hr.const_mul 3)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hn)
  simp [budget, add_div, div_self hpos.ne', mul_div_assoc]

end Cslib.MachineLearning.KLUCB
