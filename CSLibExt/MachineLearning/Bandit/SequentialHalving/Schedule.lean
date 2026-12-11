/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log

/-!
# Sequential halving: the phase schedule

Sequential halving is an algorithm that identifies an arm of a stochastic bandit with $k$ arms
from a budget of $T$ pulls. It runs $R = \lceil \log_2 k \rceil$ phases $r = 0, \dots, R - 1$.
Phase $r$ starts with $m_r$ arms in play, where $m_0 = k$ and $m_{r+1} = \lceil m_r / 2 \rceil$,
and samples each of them $t_r = \lfloor T / (m_r R) \rfloor$ times. This file defines the
schedule: the number of phases $R$, the survivor counts $m_r$, the phase lengths $t_r$, the
numbers $b_r = \sum_{s < r} t_s$ of samples of each arm in play taken before phase $r$, the
numbers $P_r = \sum_{s < r} m_s t_s$ of rounds before phase $r$, and the total number of pulls
$P_R$.

## Main statements

* For $k \ge 1$ arms, every survivor count is positive and $m_R = 1$: one arm is left after the
  last phase.
* For all $k$ and $T$, the schedule uses at most $T$ pulls: $\sum_{r < R} m_r t_r \le T$.

## Conventions

Phases are counted from $0$, as in the source. The phase length is a natural-number quotient,
rounded down, and it is $0$ when $m_r R = 0$, in particular for $k \le 1$, where $R = 0$.

## References

* Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
  Proceedings of the 30th International Conference on Machine Learning (ICML 2013), Atlanta,
  PMLR 28(3), 2013, pp. 1238–1246 (article), Algorithm 2 (Sequential Halving, p. 1243) and the proof
  of Theorem 4.1 (statement on p. 1242); copy read at http://proceedings.mlr.press/v28/karnin13.pdf;
  publisher record https://proceedings.mlr.press/v28/karnin13.html.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.SequentialHalving

/-- **Number of phases of sequential halving.** For $k$ arms, sequential halving runs
$R = \lceil \log_2 k \rceil$ phases, where $R$ is the least natural number with $k \le 2^R$; in
particular $R = 0$ for $k \le 1$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 2 (p. 1243) (states the phases
$r = 0, \dots, \lceil \log_2 n \rceil - 1$ for
$n$ arms); copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
def numPhases (k : ℕ) : ℕ := Nat.clog 2 k

/-- **Survivor counts of sequential halving.** For $k$ arms, the number $m_r$ of arms in play at
the start of phase $r$ (counted from $0$): $m_0 = k$ and $m_{r+1} = \lceil m_r / 2 \rceil$,
computed as the natural-number quotient $\lfloor (m_r + 1) / 2 \rfloor$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, lines 1 and 4 (p. 1243) (state $S_0 = [n]$ and that $S_{r+1}$
has $\lceil |S_r| / 2 \rceil$ arms); copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
def survivorCount (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r + 1 => (survivorCount k r + 1) / 2

/-- **Phase lengths of sequential halving.** For $k$ arms and a budget of $T$ pulls, the number
$t_r = \lfloor T / (m_r R) \rfloor$ of samples of each arm in play during phase $r$, where $m_r$
is the survivor count and $R = \lceil \log_2 k \rceil$ the number of phases. The quotient is the
natural-number quotient, rounded down, and it is $0$ when $m_r R = 0$, in particular for
$k \le 1$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 3 (p. 1243) (states
$t_r = \lfloor T / (|S_r| \lceil \log_2 n \rceil) \rfloor$); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf. -/
def phaseLength (k T r : ℕ) : ℕ := T / (survivorCount k r * numPhases k)

/-- **Stack offsets of sequential halving.** For $k$ arms and a budget of $T$ pulls, the sum
$b_r = \sum_{s < r} t_s$ of the phase lengths of the phases before phase $r$: the number of
samples of an arm in play at phase $r$ taken before phase $r$, so that phase $r$ uses its
samples numbered $b_r, \dots, b_r + t_r - 1$, counted from $0$.

Source: introduced here, for the sampling of Algorithm 2, line 3 (p. 1243) of Z. Karnin, T. Koren
and O.
Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International
Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not number the samples of an arm. -/
def stackOffset (k T r : ℕ) : ℕ := ∑ s ∈ range r, phaseLength k T s

/-- **Phase starts of sequential halving.** For $k$ arms and a budget of $T$ pulls, the number
$P_r = \sum_{s < r} m_s t_s$ of pulls made before phase $r$, where $m_s$ is the survivor count
and $t_s$ the phase length of phase $s$; phase $r$ occupies the rounds
$P_r, \dots, P_{r+1} - 1$, counted from $0$.

Source: introduced here, for the phases of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not order the pulls in time. -/
def phaseStart (k T r : ℕ) : ℕ := ∑ s ∈ range r, survivorCount k s * phaseLength k T s

/-- **Pulls used by sequential halving.** For $k$ arms and a budget of $T$ pulls, the total
number $P_R = \sum_{r < R} m_r t_r$ of pulls of the $R = \lceil \log_2 k \rceil$ phases, where
$m_r$ is the survivor count and $t_r$ the phase length of phase $r$.

Source: introduced here, for the pulls of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf. -/
def budgetUsed (k T : ℕ) : ℕ := phaseStart k T (numPhases k)

variable {k : ℕ}

private theorem survivorCount_succ (k r : ℕ) :
    survivorCount k (r + 1) = (survivorCount k r + 1) / 2 := rfl

/- The survivor count in closed form, `m_r = ⌈k / 2^r⌉ = ⌊(k + 2^r - 1) / 2^r⌋`. -/
private theorem survivorCount_eq (k r : ℕ) : survivorCount k r = (k + 2 ^ r - 1) / 2 ^ r := by
  induction r with
  | zero => simp [survivorCount]
  | succ r ih =>
    rw [survivorCount_succ, ih]
    have hp : 0 < 2 ^ r := Nat.two_pow_pos r
    rw [← Nat.add_div_right _ hp, Nat.div_div_eq_div_mul, pow_succ]
    congr 1
    omega

/- `⌊(k + x - 1) / x⌋ = 1` for `1 ≤ k ≤ x`. -/
private theorem div_eq_one_of_le {k x : ℕ} (hk : 1 ≤ k) (hkx : k ≤ x) : (k + x - 1) / x = 1 := by
  have hx : 0 < x := by omega
  have h1 : k + x - 1 < 2 * x := by omega
  have h2 : 1 * x ≤ k + x - 1 := by omega
  have h3 := (Nat.div_lt_iff_lt_mul hx).2 h1
  have h4 := (Nat.le_div_iff_mul_le hx).2 h2
  omega

/-- **Survivor counts are positive.** For $k \ge 1$ arms, every survivor count of sequential
halving is positive: $m_r \ge 1$ for every phase $r$, where $m_0 = k$ and
$m_{r+1} = \lceil m_r / 2 \rceil$.

Source: introduced here, for the survivor sets of Algorithm 2, lines 1 and 4 (p. 1243) of Z. Karnin,
T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th
International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article);
copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem survivorCount_pos (hk : 1 ≤ k) (r : ℕ) : 0 < survivorCount k r := by
  induction r with
  | zero => exact hk
  | succ r ih => rw [survivorCount_succ]; omega

/-- **One arm survives sequential halving.** For $k \ge 1$ arms, the survivor count after the
last phase is $m_R = 1$, where $R = \lceil \log_2 k \rceil$, $m_0 = k$ and
$m_{r+1} = \lceil m_r / 2 \rceil$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2 (p. 1243) (outputs the arm in $S_{\lceil \log_2 n \rceil}$) and
the proof of
Theorem 4.1 (statement on p. 1242) (states that all other arms are eliminated after the rounds of
the algorithm); copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem survivorCount_numPhases (hk : 1 ≤ k) : survivorCount k (numPhases k) = 1 := by
  rw [survivorCount_eq]
  exact div_eq_one_of_le hk (Nat.le_pow_clog Nat.one_lt_two k)

/- The pulls of one phase are at most `⌊T / R⌋`. -/
private theorem survivorCount_mul_phaseLength_le (k T r : ℕ) :
    survivorCount k r * phaseLength k T r ≤ T / numPhases k := by
  rw [phaseLength, mul_comm (survivorCount k r) (numPhases k), ← Nat.div_div_eq_div_mul,
    mul_comm]
  exact Nat.div_mul_le_self _ _

/-- **Sequential halving respects its budget.** For $k$ arms and a budget of $T$ pulls, the
$R = \lceil \log_2 k \rceil$ phases use at most $T$ pulls in total:
$\sum_{r < R} m_r t_r \le T$, where $m_r$ is the survivor count and
$t_r = \lfloor T / (m_r R) \rfloor$ the phase length of phase $r$ (natural-number quotient,
$0$ when $m_r R = 0$). This holds for every $k$ and $T$, including $k \le 1$ and $T = 0$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), proof of Theorem 4.1 (statement on p. 1242) (states that the algorithm does
not exceed the budget of $T$ arm
pulls); copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem budgetUsed_le (k T : ℕ) : budgetUsed k T ≤ T := by
  calc budgetUsed k T = ∑ s ∈ range (numPhases k), survivorCount k s * phaseLength k T s := rfl
    _ ≤ ∑ _s ∈ range (numPhases k), T / numPhases k :=
        sum_le_sum fun s _ ↦ survivorCount_mul_phaseLength_le k T s
    _ = numPhases k * (T / numPhases k) := by rw [sum_const_nat fun _ _ ↦ rfl, card_range]
    _ ≤ T := Nat.mul_div_le T (numPhases k)

end Cslib.MachineLearning.Bandit.SequentialHalving
