/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSampling
public import CSLibExt.MachineLearning.Bandit.Trajectory
public import MathlibExt.Probability.Statistics.Sequential.BinaryCountMass
public import MathlibExt.Probability.Statistics.Sequential.Ville
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Mixture likelihood-ratio evidence on a Bernoulli bandit

On a $k$-armed bandit whose arm $i$ has the Bernoulli reward law with mean $p_i \in (0, 1)$
(reward $1$ with probability $p_i$, reward $0$ otherwise), run with any policy, fix a finite set
$A$ of arms and a function $q : \mathbb N \times \mathbb N \to \mathbb R$ with $q(0, 0) = 1$,
$q > 0$ and $q(s + 1, f) + q(s, f + 1) = q(s, f)$. After $n$ rounds, let $S_i$ and $F_i$ be the
numbers of rounds in which arm $i$ was pulled with reward $1$, resp. with a reward other than
$1$. The evidence

$$L_n = \prod_{i \in A} \frac{q(S_i, F_i)}{p_i^{S_i} (1 - p_i)^{F_i}}$$

is a martingale for the observation filtration of the infinite trajectory, with $L_0 = 1$, and
Ville's inequality bounds the probability that it ever reaches $1 / \delta$ by $\delta$.

## Main definitions

* `failCount i h`: the rounds of a history in which arm `i` was pulled with a reward other than
  `1`; the rounds with reward `1` are counted by `successCount i h` of
  `CSLibExt.MachineLearning.Bandit.ThompsonSampling`.
* `IsSequentialCountMass q`: the three conditions on `q` above.
* `countMassRatio q x s f`: the factor `q s f / (x ^ s * (1 - x) ^ f)`.
* `countMassEvidence q p A h`, `evidenceProcess q p A n ω`: the evidence on a history, and on the
  first `n` rounds of a trajectory.

## Main results

* `martingale_evidenceProcess`: the evidence process is a martingale under `trajectoryLaw ν π`.
* `trajectoryLaw_real_exists_le_evidenceProcess`: Ville's bound
  `P(∃ n, 1 / δ ≤ L_n) ≤ δ` for every `δ > 0`.

## References

* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual
  Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49 (2016),
  pp. 998–1027, <https://proceedings.mlr.press/v49/garivier16a.pdf>, §4, Theorem 10 and its proof
  sketch (PDF pp. 10–11 of 30), Appendix C.1 (PDF pp. 25–26 of 30).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

section Counts

/-- **Failure count.** The number of rounds of a history $h$ in which arm $i$ was chosen and its
reward was not $1$: the pull count of $i$ minus its success count.

A reward other than $0$ or $1$, which a Bernoulli arm gives with probability zero, counts as a
failure.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the observations $X^a_{N_a(t)}$ of arm $a$ up to time $t$ and the empirical
means in the closed form (7)); the source does not define a failure count. -/
noncomputable def failCount {n : ℕ} (i : Fin k) (h : History k n) : ℕ :=
  pullCount i h - successCount i h

/-- **The success count as a sum.** For a history $h$ of $n$ rounds and an arm $i$, the success
count of $i$ is $\sum_{t < n} \mathbf 1[a_t = i \text{ and } x_t = 1]$, where $(a_t, x_t)$ is the
arm and the reward of round $t$ (rounds counted from $0$).

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the observations of each arm up to time $t$); the source does not state this
identity. -/
theorem successCount_eq_sum {n : ℕ} (i : Fin k) (h : History k n) :
    successCount i h = ∑ t, if (h t).1 = i ∧ (h t).2 = 1 then 1 else 0 :=
  card_filter _ _

/-- **Failures are at most pulls.** For a history $h$ and an arm $i$, the failure count of $i$ is
at most its number of pulls $N_i$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the number of draws $N_a(t)$ of arm $a$); the source does not state this
inequality. -/
theorem failCount_le_pullCount {n : ℕ} (i : Fin k) (h : History k n) :
    failCount i h ≤ pullCount i h :=
  Nat.sub_le _ _

/-- **Successes and failures add up to pulls.** For a history $h$ and an arm $i$, the success count
of $i$ plus its failure count equals its number of pulls $N_i$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the number of draws $N_a(t)$ of arm $a$); the source does not state this
identity. -/
theorem successCount_add_failCount {n : ℕ} (i : Fin k) (h : History k n) :
    successCount i h + failCount i h = pullCount i h := by
  have := successCount_le_pullCount i h
  rw [failCount]
  omega

/-- **Success count after one more round.** Append to a history $h$ of $t$ rounds a round in which
arm $a$ is pulled with reward $x \in \mathbb R$. The success count of an arm $i$ then grows by one
if $a = i$ and $x = 1$, and is unchanged otherwise.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the observations of each arm up to time $t$); the source does not state this
recursion. -/
theorem successCount_snoc {t : ℕ} (i : Fin k) (h : History k t) (a : Fin k) (x : ℝ) :
    successCount i (Fin.snoc h (a, x) : History k (t + 1)) =
      successCount i h + if a = i ∧ x = 1 then 1 else 0 := by
  rw [successCount_eq_sum, successCount_eq_sum, Fin.sum_univ_castSucc]
  simp

/-- **Failure count after one more round.** Append to a history $h$ of $t$ rounds a round in which
arm $a$ is pulled with reward $x \in \mathbb R$. The failure count of an arm $i$ then grows by one
if $a = i$ and $x \ne 1$, and is unchanged otherwise.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the observations of each arm up to time $t$); the source does not state this
recursion. -/
theorem failCount_snoc {t : ℕ} (i : Fin k) (h : History k t) (a : Fin k) (x : ℝ) :
    failCount i (Fin.snoc h (a, x) : History k (t + 1)) =
      failCount i h + if a = i ∧ x ≠ 1 then 1 else 0 := by
  have hle := successCount_le_pullCount i h
  rw [failCount, failCount, pullCount_snoc, successCount_snoc]
  by_cases ha : a = i
  · subst ha
    by_cases hx : x = 1
    · simp [hx]
    · simp [hx]
      omega
  · simp [ha]

/-- **The failure count is measurable.** For every arm $i$ and every $n$, the failure count of $i$
is a measurable function of the history of $n$ rounds, for the product σ-algebra on histories and
the discrete σ-algebra on $\mathbb N$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (statistics of the observations up to time $t$); the source does not state this
measurability. -/
theorem measurable_failCount {n : ℕ} (i : Fin k) :
    Measurable (failCount i : History k n → ℕ) :=
  (measurable_of_countable fun c : ℕ × ℕ ↦ c.1 - c.2).comp
    ((measurable_pullCount i).prodMk (measurable_successCount i))

end Counts


section Evidence

variable {q : ℕ → ℕ → ℝ}

/-- **Count-mass evidence of a history.** For a real function $q$ on count pairs, means
$p_i \in [0, 1]$ and a finite set $A$ of arms, the product over $i \in A$ of
$q(S_i, F_i) / (p_i^{S_i} (1 - p_i)^{F_i})$, where $S_i$ and $F_i$ are the success and failure
counts of arm $i$ in the history.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood, which mixes the Bernoulli
likelihoods of two arms); the source does not state this form for a general count function or a
general set of arms. -/
noncomputable def countMassEvidence (q : ℕ → ℕ → ℝ) (p : Fin k → unitInterval)
    (A : Finset (Fin k)) {n : ℕ} (h : History k n) : ℝ :=
  ∏ i ∈ A, countMassRatio q (p i) (successCount i h) (failCount i h)

/-- **Count-mass evidence process.** For a real function $q$ on count pairs, parameters
$p_i\in[0,1]$ and a finite set $A$ of arms, write $S_i,F_i$ for the success and failure counts
in the first $n$ rounds of an infinite trajectory. The value at time $n$ is the product over
$i\in A$ of $q(S_i,F_i)/(p_i^{S_i}(1-p_i)^{F_i})$, with division by zero interpreted as zero.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood, which mixes the Bernoulli
likelihoods of two arms); the source does not state this form for a general count function or a
general set of arms. -/
noncomputable def evidenceProcess (q : ℕ → ℕ → ℝ) (p : Fin k → unitInterval)
    (A : Finset (Fin k)) (n : ℕ) (ω : Trajectory k) : ℝ :=
  countMassEvidence q p A (Trajectory.prefix n ω)

/-- **The evidence is nonnegative.** For a sequential count mass $q$, parameters $p_i \in [0, 1]$,
a finite set $A$ of arms and a history $h$, the evidence
$\prod_{i \in A} q(S_i, F_i) / (p_i^{S_i} (1 - p_i)^{F_i})$ is nonnegative, where $S_i$ and $F_i$
are the success and failure counts of arm $i$ in $h$ and division by zero is read as zero.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood, a probability distribution); the
source does not state this inequality. -/
theorem countMassEvidence_nonneg (hq : IsSequentialCountMass q) (p : Fin k → unitInterval)
    (A : Finset (Fin k)) {n : ℕ} (h : History k n) : 0 ≤ countMassEvidence q p A h :=
  prod_nonneg fun i _ => countMassRatio_nonneg hq (p i).2 _ _

/-- **Evidence of the empty history.** For a sequential count mass $q$, parameters
$p_i \in [0, 1]$ and a finite set $A$ of arms, the evidence of the history of zero rounds is $1$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood); the source does not state this
case. -/
theorem countMassEvidence_zero (hq : IsSequentialCountMass q) (p : Fin k → unitInterval)
    (A : Finset (Fin k)) (h : History k 0) : countMassEvidence q p A h = 1 := by
  have hs : ∀ i, successCount i h = 0 := fun i => by simp [successCount]
  have hf : ∀ i, failCount i h = 0 := fun i => by simp [failCount, pullCount]
  simp [countMassEvidence, countMassRatio, hs, hf, hq.zero_zero]

/-- **The evidence process starts at one.** For a sequential count mass $q$, parameters
$p_i \in [0, 1]$, a finite set $A$ of arms and every infinite trajectory $\omega$, the evidence of
the first $0$ rounds of $\omega$ is $1$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood); the source does not state this
case. -/
theorem evidenceProcess_zero (hq : IsSequentialCountMass q) (p : Fin k → unitInterval)
    (A : Finset (Fin k)) (ω : Trajectory k) : evidenceProcess q p A 0 ω = 1 :=
  countMassEvidence_zero hq p A _

/-- **The evidence is measurable.** For every real function $q$ on count pairs, parameters
$p_i \in [0, 1]$, finite set $A$ of arms and $n \in \mathbb N$, the evidence is a measurable
function of the history of $n$ rounds.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood as a density); the source does not
state this measurability. -/
theorem measurable_countMassEvidence (q : ℕ → ℕ → ℝ) (p : Fin k → unitInterval)
    (A : Finset (Fin k)) {n : ℕ} :
    Measurable (countMassEvidence q p A : History k n → ℝ) := by
  change Measurable fun h : History k n =>
    ∏ i ∈ A, countMassRatio q (p i) (successCount i h) (failCount i h)
  refine Finset.measurable_prod A fun i _ => ?_
  exact (measurable_of_countable fun c : ℕ × ℕ ↦ countMassRatio q (p i) c.1 c.2).comp
    ((measurable_successCount i).prodMk (measurable_failCount i))

/-- **Bound on the evidence.** For a sequential count mass $q$, parameters $0 < p_i < 1$ for every
arm $i$, a finite set $A$ of arms and a history of $n$ rounds, the evidence is at most
$\prod_{i \in A} p_i^{-n} (1 - p_i)^{-n}$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood); the source does not state this
bound. -/
theorem countMassEvidence_le (hq : IsSequentialCountMass q) {p : Fin k → unitInterval}
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (A : Finset (Fin k)) {n : ℕ} (h : History k n) :
    countMassEvidence q p A h ≤ ∏ i ∈ A, ((p i : ℝ)⁻¹ ^ n * (1 - (p i : ℝ))⁻¹ ^ n) :=
  prod_le_prod₀
    (fun i _ => countMassRatio_nonneg hq (p i).2 _ _)
    (fun i _ => countMassRatio_le hq (hp i)
      ((successCount_le_pullCount i h).trans (pullCount_le i h))
      ((failCount_le_pullCount i h).trans (pullCount_le i h)))

private theorem integrable_countMassEvidence_comp (hq : IsSequentialCountMass q)
    {p : Fin k → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (A : Finset (Fin k))
    {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → History k n} (hg : Measurable g) :
    Integrable (fun a => countMassEvidence q p A (g a)) μ :=
  Integrable.of_mem_Icc 0 _ ((measurable_countMassEvidence q p A).comp hg).aemeasurable
    (ae_of_all _ fun a =>
      Set.mem_Icc.2 ⟨countMassEvidence_nonneg hq p A (g a), countMassEvidence_le hq hp A (g a)⟩)

/-- **Rounds of other arms leave the evidence unchanged.** For every real function $q$ on count
pairs, parameters $p_i \in [0, 1]$, a finite set $A$ of arms, a history $h$ of $n$ rounds, an arm
$a \notin A$ and a reward $x \in \mathbb R$, the evidence of $h$ followed by a pull of $a$ with
reward $x$ equals the evidence of $h$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood keeps the likelihoods of the arms
other than $a$ and $b$); the source does not state this identity. -/
theorem countMassEvidence_snoc_of_notMem (p : Fin k → unitInterval) {A : Finset (Fin k)}
    {n : ℕ} (h : History k n) {a : Fin k} (ha : a ∉ A) (x : ℝ) :
    countMassEvidence q p A (Fin.snoc h (a, x) : History k (n + 1)) =
      countMassEvidence q p A h := by
  refine prod_congr rfl fun i hi => ?_
  have hia : a ≠ i := fun hai => ha (hai ▸ hi)
  simp [successCount_snoc, failCount_snoc, hia]

/-- **One-step identity of the evidence.** For a sequential count mass $q$, means
$p_i \in (0, 1)$, a finite set $A$ of arms, a history $h$ and an arm $a$, let $L(h)$ be the
product of the selected arms’ count-mass ratios and $h \cdot (a,x)$ the history followed by a
pull of $a$ with reward $x$. Then $p_a\,L(h \cdot (a, 1)) + (1 - p_a)\,L(h \cdot (a, 0)) = L(h)$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood); the source does not state this
one-step identity for a general count mass. -/
theorem countMassEvidence_snoc_step (hq : IsSequentialCountMass q) {p : Fin k → unitInterval}
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (A : Finset (Fin k)) {n : ℕ} (h : History k n)
    (a : Fin k) :
    (p a : ℝ) * countMassEvidence q p A (Fin.snoc h (a, 1) : History k (n + 1)) +
        (1 - (p a : ℝ)) * countMassEvidence q p A (Fin.snoc h (a, 0) : History k (n + 1)) =
      countMassEvidence q p A h := by
  by_cases ha : a ∈ A
  · have hrest : ∀ x : ℝ, ∏ i ∈ A.erase a, countMassRatio q (p i)
        (successCount i (Fin.snoc h (a, x) : History k (n + 1)))
        (failCount i (Fin.snoc h (a, x) : History k (n + 1))) =
        ∏ i ∈ A.erase a, countMassRatio q (p i) (successCount i h) (failCount i h) := by
      intro x
      refine prod_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun hai => ne_of_mem_erase hi hai.symm
      simp [successCount_snoc, failCount_snoc, hia]
    unfold countMassEvidence
    rw [← mul_prod_erase A _ ha, ← mul_prod_erase A _ ha, ← mul_prod_erase A _ ha, hrest, hrest]
    have h1s : successCount a (Fin.snoc h (a, 1) : History k (n + 1)) = successCount a h + 1 := by
      simp [successCount_snoc]
    have h1f : failCount a (Fin.snoc h (a, 1) : History k (n + 1)) = failCount a h := by
      simp [failCount_snoc]
    have h0s : successCount a (Fin.snoc h (a, 0) : History k (n + 1)) = successCount a h := by
      simp [successCount_snoc]
    have h0f : failCount a (Fin.snoc h (a, 0) : History k (n + 1)) = failCount a h + 1 := by
      simp [failCount_snoc]
    rw [h1s, h1f, h0s, h0f, ← countMassRatio_step hq (hp a) (successCount a h) (failCount a h)]
    ring
  · rw [countMassEvidence_snoc_of_notMem p h ha, countMassEvidence_snoc_of_notMem p h ha]
    ring

end Evidence

section Martingale

variable {q : ℕ → ℕ → ℝ}

private theorem measurable_init (n : ℕ) :
    Measurable (fun h : History k (n + 1) ↦ (Fin.init h : History k n)) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- **One step of the evidence under the canonical bandit model.** If every arm $i$ has the reward
law giving mass $p_i \in (0, 1)$ to $1$ and $1 - p_i$ to $0$, then for any policy, any
measurable set $B$ of histories of $n$ rounds, any finite set $A$ of arms and any sequential
count mass $q$, the integral of the evidence of $n + 1$ rounds over the histories whose first $n$
rounds lie in $B$ equals the integral of the evidence of $n$ rounds over $B$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood, built with the policy's action
kernels, is a probability distribution); the source does not state this set-integral identity for
a general count mass. -/
theorem setIntegral_preimage_init_countMassEvidence (ν : StochasticBandit k) (π : Policy k)
    {p : Fin k → unitInterval} (hν : ∀ i, ν.law i = bernoulliMeasure (1 : ℝ) 0 (p i))
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (hq : IsSequentialCountMass q) (A : Finset (Fin k))
    {n : ℕ} {B : Set (History k n)} (hB : MeasurableSet B) :
    ∫ h in (fun h : History k (n + 1) ↦ (Fin.init h : History k n)) ⁻¹' B,
        countMassEvidence q p A h ∂canonicalLaw ν π (n + 1) =
      ∫ h in B, countMassEvidence q p A h ∂canonicalLaw ν π n := by
  have hsnoc := History.measurable_snoc (k := k) n
  rw [canonicalLaw_succ, setIntegral_map ((measurable_init n) hB)
    (measurable_countMassEvidence q p A).aestronglyMeasurable hsnoc.aemeasurable]
  have hset : (fun p : (History k n × Fin k) × ℝ ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))) ⁻¹'
        ((fun h : History k (n + 1) ↦ (Fin.init h : History k n)) ⁻¹' B) =
      (B ×ˢ Set.univ) ×ˢ Set.univ := by
    ext x
    simp [Fin.init_snoc]
  rw [hset, Measure.setIntegral_compProd (hB.prod MeasurableSet.univ) MeasurableSet.univ
    (integrable_countMassEvidence_comp hq hp A hsnoc).integrableOn]
  have hinner : ∀ c : History k n × Fin k,
      ∫ x in Set.univ, countMassEvidence q p A (Fin.snoc c.1 (c.2, x) : History k (n + 1))
        ∂(ν.rewardKernel n c) = countMassEvidence q p A c.1 := by
    intro c
    rw [Measure.restrict_univ, StochasticBandit.rewardKernel_apply, hν,
      integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
    exact countMassEvidence_snoc_step hq hp A c.1 c.2
  simp_rw [hinner]
  rw [Measure.setIntegral_compProd hB MeasurableSet.univ
    (integrable_countMassEvidence_comp hq hp A measurable_fst).integrableOn]
  simp

/-- **The evidence is a martingale.** If every arm $i$ of a $k$-armed bandit has the reward law
giving mass $p_i \in (0, 1)$ to $1$ and $1 - p_i$ to $0$, then for any policy (a sequence of
probability kernels from the observed past to the arms), any finite set $A$ of arms and any
sequential count mass $q$, the evidence process
$L_n = \prod_{i \in A} q(S_i, F_i) / (p_i^{S_i} (1 - p_i)^{F_i})$ is a martingale for the
observation filtration under the infinite bandit observation law.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
proof sketch of Theorem 10 (PDF pp. 10–11 of 30) and Appendix C.1 (PDF pp. 25–26 of 30) (bound
$\mathbb P(T_{a,b} < \infty)$ through the Krichevsky–Trofimov distribution of Lemma 11 for
Bernoulli bandits); the source does not state this martingale property. -/
theorem martingale_evidenceProcess (ν : StochasticBandit k) (π : Policy k)
    {p : Fin k → unitInterval} (hν : ∀ i, ν.law i = bernoulliMeasure (1 : ℝ) 0 (p i))
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (hq : IsSequentialCountMass q) (A : Finset (Fin k)) :
    Martingale (evidenceProcess q p A) (observationFiltration k) (trajectoryLaw ν π) := by
  have hadp : StronglyAdapted (observationFiltration k) (evidenceProcess q p A) := fun n =>
    ((measurable_countMassEvidence q p A).comp
      (comap_measurable (Trajectory.prefix (k := k) n))).stronglyMeasurable
  have hint : ∀ n, Integrable (evidenceProcess q p A n) (trajectoryLaw ν π) := fun n =>
    integrable_countMassEvidence_comp hq hp A (Trajectory.measurable_prefix n)
  refine martingale_of_setIntegral_eq_succ hadp hint fun n s hs => ?_
  obtain ⟨B, hB, rfl⟩ := hs
  have hpre : Trajectory.prefix (k := k) n ⁻¹' B = Trajectory.prefix (n + 1) ⁻¹'
      ((fun h : History k (n + 1) ↦ (Fin.init h : History k n)) ⁻¹' B) := by
    ext ω
    rfl
  have h0 : ∫ ω in Trajectory.prefix n ⁻¹' B, evidenceProcess q p A n ω ∂trajectoryLaw ν π =
      ∫ h in B, countMassEvidence q p A h ∂canonicalLaw ν π n := by
    rw [← map_prefix_trajectoryLaw ν π n, setIntegral_map hB
      (measurable_countMassEvidence q p A).aestronglyMeasurable
      (Trajectory.measurable_prefix n).aemeasurable]
    rfl
  have h1 : ∫ ω in Trajectory.prefix n ⁻¹' B, evidenceProcess q p A (n + 1) ω
      ∂trajectoryLaw ν π =
      ∫ h in (fun h : History k (n + 1) ↦ (Fin.init h : History k n)) ⁻¹' B,
        countMassEvidence q p A h ∂canonicalLaw ν π (n + 1) := by
    rw [← map_prefix_trajectoryLaw ν π (n + 1), setIntegral_map ((measurable_init n) hB)
      (measurable_countMassEvidence q p A).aestronglyMeasurable
      (Trajectory.measurable_prefix (n + 1)).aemeasurable, ← hpre]
    rfl
  rw [h0, h1, setIntegral_preimage_init_countMassEvidence ν π hν hp hq A hB]

/-- **Ville's bound for Bernoulli count-mass evidence.** If every arm $i$ of a $k$-armed
bandit has the reward law giving mass $p_i \in (0, 1)$ to $1$ and $1 - p_i$ to $0$, then for any
policy (a sequence of probability kernels from the observed past to the arms), any finite
set $A$ of arms, any sequential count mass $q$ and any $\delta > 0$, the probability under the
infinite bandit observation law that the evidence
$L_n = \prod_{i \in A} q(S_i, F_i) / (p_i^{S_i} (1 - p_i)^{F_i})$ ever reaches $1 / \delta$ is at
most $\delta$:

$$\mathbb P\bigl(\exists n,\ 1 / \delta \le L_n\bigr) \le \delta.$$

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
proof sketch of Theorem 10 (PDF pp. 10–11 of 30) and Appendix C.1 (PDF pp. 25–26 of 30) (bound,
for Bernoulli bandits and the Krichevsky–Trofimov distribution of Lemma 11, the probability that
the mixture likelihood of two arms ever exceeds the likelihood at the true means by the threshold
factor); the source does not state this bound for a general count mass or a general set of
arms. -/
theorem trajectoryLaw_real_exists_le_evidenceProcess (ν : StochasticBandit k) (π : Policy k)
    {p : Fin k → unitInterval} (hν : ∀ i, ν.law i = bernoulliMeasure (1 : ℝ) 0 (p i))
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (hq : IsSequentialCountMass q) (A : Finset (Fin k))
    {δ : ℝ} (hδ : 0 < δ) :
    (trajectoryLaw ν π).real {ω | ∃ n, 1 / δ ≤ evidenceProcess q p A n ω} ≤ δ := by
  have hville := (martingale_evidenceProcess ν π hν hp hq A).supermartingale.ville_maximal_ineq
    (fun n ω => countMassEvidence_nonneg hq p A _) (one_div_pos.2 hδ)
  have h0 : ∫ ω, evidenceProcess q p A 0 ω ∂trajectoryLaw ν π = 1 := by
    simp [evidenceProcess_zero hq]
  rw [h0] at hville
  calc (trajectoryLaw ν π).real {ω | ∃ n, 1 / δ ≤ evidenceProcess q p A n ω}
      = δ * (1 / δ * (trajectoryLaw ν π).real
          {ω | ∃ n, 1 / δ ≤ evidenceProcess q p A n ω}) := by
        rw [← mul_assoc, mul_one_div_cancel hδ.ne', one_mul]
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hville hδ.le
    _ = δ := mul_one δ

end Martingale

end Cslib.MachineLearning.Bandit
