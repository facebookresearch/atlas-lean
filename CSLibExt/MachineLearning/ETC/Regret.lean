/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.ETC.Basic
public import CSLibExt.MachineLearning.ETC.Concentration
public import CSLibExt.MachineLearning.ETC.Tuning
public import CSLibExt.MachineLearning.UCB.RegretBound

/-!
# The regret of explore-then-commit

This module bounds the regret of explore-then-commit with parameter `m` (`etc`), following
T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Section 6.1, on stochastic bandits whose
rewards are `1`-subgaussian.

## Main statements

* `regret_etc_le`: with `k` arms and `m k ≤ n`,
  `R_n ≤ m ∑_i Δ_i + (n - m k) ∑_i Δ_i exp (-m Δ_i² / 4)` (Theorem 6.1).
* `regret_etc_two_le`: with two arms of gap `Δ = |μ_0 - μ_1| > 0` and the exploration budget
  `m = tunedBudget n Δ`, `R_n ≤ min (n Δ, Δ + (4 / Δ) (1 + max (0, log (n Δ² / 4))))` for every
  horizon `n` (equation (6.6)).

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  DOI 10.1017/9781108571401; authors' online edition
  <https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1: Algorithm 1 and Theorem 6.1
  with (6.1)–(6.2), p. 92, and (6.3)–(6.6), p. 93.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

namespace Cslib.MachineLearning.ETC

variable {k : ℕ}

/-! ### From pull counts to the regret -/

/- For a policy whose kernels are the point masses at the measurable maps `f t`: if, on all stacks
`x`, the pull count of arm `i` over the first `n` rounds of the run of `f` on `x` is at most
`c + d 1_E(x)`, for a measurable set `E` of stacks, then its expectation under the canonical law is
at most `c + d P(E)`, where `P` is the law of the stacks. -/
private theorem integral_pullCount_le_of_detRun (ν : StochasticBandit k) (p : Policy k)
    {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hp : ∀ t, p.kernel t = Kernel.deterministic (f t) (hf t)) {n : ℕ} (i : Fin k) {c d : ℝ}
    {E : Set (ℕ → Fin k → ℝ)} (hE : MeasurableSet E)
    (hpath : ∀ x, (pullCount i (detRun f x n) : ℝ) ≤ c + d * E.indicator 1 x) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n ≤ c + d * (UCB.stackLaw ν).real E := by
  rw [integral_canonicalLaw_eq_integral_detRun ν p hf hp n (g := fun h ↦ (pullCount i h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))]
  have hmeasT : Measurable fun x : ℕ → Fin k → ℝ ↦ (pullCount i (detRun f x n) : ℝ) :=
    (measurable_of_countable Nat.cast).comp ((measurable_pullCount i).comp
      (measurable_detRun hf n))
  have hTint : Integrable (fun x : ℕ → Fin k → ℝ ↦ (pullCount i (detRun f x n) : ℝ))
      (UCB.stackLaw ν) :=
    (integrable_const (n : ℝ)).mono' hmeasT.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast pullCount_le i _)
  have hI : Integrable (E.indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) (UCB.stackLaw ν) :=
    (integrable_const (1 : ℝ)).indicator hE
  calc ∫ x, (pullCount i (detRun f x n) : ℝ) ∂UCB.stackLaw ν
      ≤ ∫ x, (c + d * E.indicator 1 x) ∂UCB.stackLaw ν :=
        integral_mono hTint ((integrable_const c).add (hI.const_mul d)) hpath
    _ = c + d * (UCB.stackLaw ν).real E := by
        rw [integral_add (integrable_const c) (hI.const_mul d), integral_const, probReal_univ,
          one_smul, integral_const_mul, integral_indicator_one hE]

/- For a bandit with finite means, `m * k ≤ n`, and a policy whose kernels are the point masses at
the measurable maps `f t`: if, on all stacks `x`, the run of `f` plays each arm `i` at most `m`
times in its first `n` rounds, plus `n - m k` times when the mean of the first `m` entries of the
stack of arm `i` is at least that of an arm `a`, and if this last event has probability at most
`exp (-m (μ_a - μ_i)² / 4)` under the law of the stacks whenever `μ_i < μ_a`, then
`R_n ≤ m ∑_i Δ_i + (n - m k) ∑_i Δ_i exp (-m Δ_i² / 4)`. -/
private theorem regret_le_of_detRun [NeZero k] (ν : StochasticBandit k) (hν : ν.HasFiniteMeans)
    (p : Policy k) {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hp : ∀ t, p.kernel t = Kernel.deterministic (f t) (hf t)) {m n : ℕ} (hn : m * k ≤ n)
    (hpath : ∀ i a x, pullCount i (detRun f x n) ≤
      m + if UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m then n - m * k
        else 0)
    (htail : ∀ i a, ν.mean i < ν.mean a → (UCB.stackLaw ν).real
      {x | UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m} ≤
        exp (-(m : ℝ) * (ν.mean a - ν.mean i) ^ 2 / 4)) :
    regret ν p n ≤ m * ∑ i, (ν.maxMean - ν.mean i) +
      ((n : ℝ) - m * k) * ∑ i, (ν.maxMean - ν.mean i) *
        exp (-(m : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  have hnk : (0 : ℝ) ≤ n - m * k := by
    have : ((m * k : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  rw [regret_eq_sum_sub_mul_integral_pullCount ν p hν n, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hΔ0 : 0 ≤ ν.maxMean - ν.mean i := sub_nonneg.2 (ν.mean_le_maxMean i)
  rcases hΔ0.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  have hE : MeasurableSet
      {x : ℕ → Fin k → ℝ | UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m} :=
    measurableSet_le (UCB.measurable_empMean_entry a m) (UCB.measurable_empMean_entry i m)
  have hT := integral_pullCount_le_of_detRun ν p hf hp (n := n) i (c := m)
    (d := (n : ℝ) - m * k) hE fun x ↦ by
      have h := hpath i a x
      by_cases hx : UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m
      · rw [ite_eq_left hx] at h
        have h' : (pullCount i (detRun f x n) : ℝ) ≤ ((m + (n - m * k) : ℕ) : ℝ) :=
          Nat.cast_le.2 h
        rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_mul] at h'
        rw [Set.indicator_of_mem (show x ∈ {x : ℕ → Fin k → ℝ |
          UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m} from hx), Pi.one_apply,
          mul_one]
        exact h'
      · rw [ite_eq_right hx, add_zero] at h
        rw [Set.indicator_of_notMem (show x ∉ {x : ℕ → Fin k → ℝ |
          UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m} from hx), mul_zero,
          add_zero]
        exact_mod_cast h
  have hP := htail i a (by rw [ha]; linarith)
  rw [ha] at hP
  calc (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n
      ≤ (ν.maxMean - ν.mean i) *
          (m + ((n : ℝ) - m * k) * exp (-(m : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4)) := by
        refine mul_le_mul_of_nonneg_left (hT.trans ?_) hΔ0
        have := mul_le_mul_of_nonneg_left hP hnk
        linarith
    _ = m * (ν.maxMean - ν.mean i) + ((n : ℝ) - m * k) *
          ((ν.maxMean - ν.mean i) * exp (-(m : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4)) := by
        ring

/- For a bandit with two arms and finite means, `Δ = |μ_0 - μ_1|`, and a policy whose kernels are
the point masses at the measurable maps `f t`: if the hypotheses of `regret_le_of_detRun` hold
when `2 m ≤ n`, if the run of `f` plays each arm at most `m` times in its first `n` rounds when
`n ≤ 2 m`, and if `m Δ ≤ Δ + (4 / Δ) max (0, log (n Δ² / 4))` and
`n Δ exp (-m Δ² / 4) ≤ 4 / Δ`, then `R_n ≤ min (n Δ, Δ + (4 / Δ) (1 + max (0, log (n Δ² / 4))))`. -/
private theorem regret_two_le_min_of_detRun (ν : StochasticBandit 2) (hν : ν.HasFiniteMeans)
    (p : Policy 2) {f : ∀ t, History 2 t → Fin 2} (hf : ∀ t, Measurable (f t))
    (hp : ∀ t, p.kernel t = Kernel.deterministic (f t) (hf t)) {m n : ℕ} {Δ : ℝ}
    (hΔ : |ν.mean 0 - ν.mean 1| = Δ)
    (hpath : m * 2 ≤ n → ∀ i a x, pullCount i (detRun f x n) ≤
      m + if UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m then n - m * 2
        else 0)
    (hshort : n ≤ m * 2 → ∀ i x, pullCount i (detRun f x n) ≤ m)
    (htail : ∀ i a, ν.mean i < ν.mean a → (UCB.stackLaw ν).real
      {x | UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s i) m} ≤
        exp (-(m : ℝ) * (ν.mean a - ν.mean i) ^ 2 / 4))
    (hm : m * Δ ≤ Δ + 4 / Δ * max 0 (log (n * Δ ^ 2 / 4)))
    (hexp : n * Δ * exp (-(m : ℝ) * Δ ^ 2 / 4) ≤ 4 / Δ) :
    regret ν p n ≤ min (n * Δ) (Δ + 4 / Δ * (1 + max 0 (log (n * Δ ^ 2 / 4)))) := by
  have hΔ0 : 0 ≤ Δ := by
    rw [← hΔ]
    exact abs_nonneg _
  have h4 : 0 ≤ 4 / Δ := div_nonneg (by norm_num) hΔ0
  have hmax : ν.maxMean = max (ν.mean 0) (ν.mean 1) := by
    refine le_antisymm ?_ (max_le (ν.mean_le_maxMean 0) (ν.mean_le_maxMean 1))
    obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
    rw [← ha]
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  -- The gaps are `0` and `Δ`.
  have hgap : ∀ i, ν.maxMean - ν.mean i = 0 ∨ ν.maxMean - ν.mean i = Δ := by
    intro i
    rw [hmax, ← hΔ]
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl <;>
      rcases le_total (ν.mean 0) (ν.mean 1) with h | h
    · right
      rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · left
      rw [max_eq_left h]
      ring
    · left
      rw [max_eq_right h]
      ring
    · right
      rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
  have hsum : ∀ G : ℝ → ℝ, G 0 = 0 → ∑ i, G (ν.maxMean - ν.mean i) = G Δ := by
    intro G hG
    rw [Fin.sum_univ_two, hmax, ← hΔ]
    rcases le_total (ν.mean 0) (ν.mean 1) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h), sub_self, hG, add_zero, neg_sub]
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h), sub_self, hG, zero_add]
  have hs1 : ∑ i, (ν.maxMean - ν.mean i) = Δ := hsum (fun d ↦ d) rfl
  have hs2 : ∑ i, (ν.maxMean - ν.mean i) * exp (-(m : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) =
      Δ * exp (-(m : ℝ) * Δ ^ 2 / 4) :=
    hsum (fun d ↦ d * exp (-(m : ℝ) * d ^ 2 / 4)) (zero_mul _)
  have hR := regret_eq_sum_sub_mul_integral_pullCount ν p hν n
  have hE0 : ∀ i, 0 ≤ ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n := fun i ↦
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  refine le_min ?_ ?_
  · -- `R_n ≤ n Δ`: every gap is at most `Δ`, and the expected pull counts sum to `n`.
    rw [hR]
    calc ∑ i, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n
        ≤ ∑ i, Δ * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n := by
          refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hE0 i)
          rcases hgap i with h | h <;> linarith
      _ = n * Δ := by rw [← mul_sum, UCB.sum_integral_pullCount, mul_comm]
  rcases le_total (m * 2) n with hlong | hle
  · -- `2 m ≤ n`: the bound `R_n ≤ m Δ + (n - 2 m) Δ exp (-m Δ² / 4)`.
    have h := regret_le_of_detRun ν hν p hf hp hlong (hpath hlong) htail
    rw [hs1, hs2] at h
    have hX : 0 ≤ Δ * exp (-(m : ℝ) * Δ ^ 2 / 4) := mul_nonneg hΔ0 (exp_pos _).le
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : ((n : ℝ) - m * (2 : ℕ)) * (Δ * exp (-(m : ℝ) * Δ ^ 2 / 4)) ≤
        n * Δ * exp (-(m : ℝ) * Δ ^ 2 / 4) := by
      push_cast
      nlinarith
    rw [mul_add, mul_one]
    linarith
  · -- `n ≤ 2 m`: every arm is played at most `m` times, so `R_n ≤ m Δ`.
    have hT : ∀ i, ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n ≤ m := fun i ↦ by
      have h := integral_pullCount_le_of_detRun ν p hf hp (n := n) i (c := m) (d := 0)
        MeasurableSet.empty fun x ↦ by simpa using (Nat.cast_le (α := ℝ)).2 (hshort hle i x)
      simpa using h
    rw [hR]
    calc ∑ i, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n
        ≤ ∑ i, (ν.maxMean - ν.mean i) * m :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hT i)
            (sub_nonneg.2 (ν.mean_le_maxMean i))
      _ = m * Δ := by rw [← sum_mul, hs1, mul_comm]
      _ ≤ Δ + 4 / Δ * (1 + max 0 (log (n * Δ ^ 2 / 4))) := by
          rw [mul_add, mul_one]
          linarith

/-! ### The regret bounds -/

/-- **Regret of explore-then-commit.** Let $\nu = (P_1, \dots, P_k)$ be a stochastic $k$-armed
bandit (`StochasticBandit`), $k \ge 1$, whose reward laws are $1$-subgaussian: for every arm $i$,
the centred reward $x \mapsto x - \mu_i$, where $\mu_i$ is the mean (`StochasticBandit.mean`) of
arm $i$, has a sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with parameter $1$
under $P_i$. Let $\mu^* = \max_i \mu_i$ be the largest mean (`StochasticBandit.maxMean`) and
$\Delta_i = \mu^* - \mu_i$ the suboptimality gap of arm $i$. For all integers $m \ge 0$ and
$n \ge mk$, the regret (`regret`) $R_n$ over $n$ rounds of explore-then-commit with parameter $m$
(`etc`) on $\nu$ satisfies

$$R_n \le m \sum_{i=1}^{k} \Delta_i + (n - mk) \sum_{i=1}^{k} \Delta_i e^{-m \Delta_i^2 / 4}.$$

The source states it for $1 \le m \le n / k$; it is proved here for $m = 0$ as well, and so for
the horizon $n = 0$. Explore-then-commit commits here to the least arm of largest mean in its
exploration rounds (`etcArm`), where the source breaks ties arbitrarily. In Lean, the arms are
`Fin k`, the source's arm $i$ being `i - 1`, and $e^x$ is `Real.exp x`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; authors' online edition
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Theorem 6.1, p. 92 (states it
for $1 \le m \le n / k$, for explore-then-commit as in Algorithm 1, p. 92). -/
theorem regret_etc_le [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) {m n : ℕ}
    (hn : m * k ≤ n) :
    regret ν (etc m) n ≤ m * ∑ i, (ν.maxMean - ν.mean i) +
      ((n : ℝ) - m * k) * ∑ i, (ν.maxMean - ν.mean i) *
        exp (-(m : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) :=
  regret_le_of_detRun ν (UCB.hasFiniteMeans_of_hasSubgaussianMGF hν) (etc m)
    (fun t ↦ measurable_etcArm m t) (fun t ↦ etc_kernel m t) hn
    (fun i a x ↦ pullCount_detRun_etcArm_le m x n i a)
    (fun _ _ h ↦ measureReal_empMean_le_empMean_le_exp hν (sub_nonneg.2 h.le) m)

/-- **Regret of explore-then-commit with two arms.** Let $\nu = (P_1, P_2)$ be a stochastic
two-armed bandit (`StochasticBandit`) whose reward laws are $1$-subgaussian: for each arm $i$, the
centred reward $x \mapsto x - \mu_i$, where $\mu_i$ is the mean (`StochasticBandit.mean`) of arm
$i$, has a sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with parameter $1$ under
$P_i$. Suppose that the gap $\Delta = |\mu_1 - \mu_2|$ is positive. For every horizon $n \ge 0$,
let

$$m = \max\Big\{1, \Big\lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \Big\rceil_+\Big\}$$

(`tunedBudget`), where $\lceil x \rceil_+$ is the least natural number $j$ with $x \le j$ and
$\log$ is the natural logarithm with $\log 0 = 0$. Then the regret (`regret`) $R_n$ over $n$
rounds of explore-then-commit with parameter $m$ (`etc`) on $\nu$ satisfies

$$R_n \le \min\{n \Delta, \Delta + \frac{4}{\Delta} (1 + \max\{0, \log \frac{n \Delta^2}{4}\})\}.$$

The source states it with the first arm optimal; here either arm may be optimal. For $n = 0$,
$\log 0 = 0$ is Lean's convention, so that $m = 1$. In Lean, the arms are `Fin 2`, the source's
arm $i$ being `i - 1`, $\lceil x \rceil_+$ is `Nat.ceil` and $\log$ is `Real.log`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; authors' online edition
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, equations (6.5) and (6.6),
p. 93 (state the bound for every $n$, for $k = 2$ with the first arm optimal and $m$ chosen as in
(6.5)). -/
theorem regret_etc_two_le {ν : StochasticBandit 2}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i))
    (hΔ : 0 < |ν.mean 0 - ν.mean 1|) (n : ℕ) :
    regret ν (etc (tunedBudget n |ν.mean 0 - ν.mean 1|)) n ≤
      min (n * |ν.mean 0 - ν.mean 1|) (|ν.mean 0 - ν.mean 1| + 4 / |ν.mean 0 - ν.mean 1| *
        (1 + max 0 (log (n * |ν.mean 0 - ν.mean 1| ^ 2 / 4)))) :=
  regret_two_le_min_of_detRun (m := tunedBudget n |ν.mean 0 - ν.mean 1|) ν
    (UCB.hasFiniteMeans_of_hasSubgaussianMGF hν) _ (fun t ↦ measurable_etcArm _ t)
    (fun t ↦ etc_kernel _ t) rfl (fun _ i a x ↦ pullCount_detRun_etcArm_le _ x n i a)
    (fun h i x ↦ pullCount_detRun_etcArm_le_of_le _ x i h)
    (fun _ _ h ↦ measureReal_empMean_le_empMean_le_exp hν (sub_nonneg.2 h.le) _)
    (tunedBudget_mul_le hΔ n) (mul_exp_neg_tunedBudget_le hΔ n)

end Cslib.MachineLearning.ETC
