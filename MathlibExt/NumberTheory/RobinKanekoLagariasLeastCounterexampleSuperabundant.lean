/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicMulLogDivMonotoneOn

/-!
# A least Kaneko–Lagarias counterexample is superabundant

The normalized harmonic bound is nondecreasing. A hypothetical least counterexample above 60
therefore beats every earlier admissible index. The indices at most 60 are outside the range
of the inequality: their divisor ratios are at most `14/5`. A finite check excludes indices
61 through 71, and the normalized harmonic bound at 72 exceeds `14/5`.

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
  Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Theorem 9.
-/

set_option autoImplicit false

namespace MetaMathlibExt

open Real

private noncomputable def normalizedHarmonicBound (n : ℕ) : ℝ :=
  exp (harmonic n : ℝ) * log (harmonic n : ℝ) / n

private theorem normalizedHarmonicBound_mono : MonotoneOn normalizedHarmonicBound (Set.Ici 1) :=
  exp_harmonic_mul_log_div_monotoneOn

private theorem divisor_sum_small :
    ∀ n : Fin 61, 5 * ArithmeticFunction.sigma 1 n.val ≤ 14 * n.val := by
  decide +kernel

private theorem divisor_sum_next :
    ∀ n : Fin 11, 5 * ArithmeticFunction.sigma 1 (61 + n.val) ≤ 11 * (61 + n.val) := by
  decide +kernel

private theorem exp_gt_of_rat_sum {x a : ℚ} (hx : 0 ≤ x)
    (ha : a < ∑ i ∈ Finset.range 16, x ^ i / (i.factorial : ℚ)) :
    (a : ℝ) < exp (x : ℝ) := by
  have h : (a : ℝ) < ∑ i ∈ Finset.range 16, (x : ℝ) ^ i / (i.factorial : ℝ) := by
    exact_mod_cast ha
  exact h.trans_le (sum_le_exp_of_nonneg (by exact_mod_cast hx) 16)

private theorem bound_at_61 : (11 / 5 : ℝ) < normalizedHarmonicBound 61 := by
  have hh : (23 / 5 : ℝ) < (harmonic 61 : ℝ) := by
    have h : (((23 / 5 : ℚ)) : ℝ) < (harmonic 61 : ℝ) :=
      Rat.cast_lt.mpr (by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h
  have he : (99 : ℝ) < exp (harmonic 61 : ℝ) := by
    have ht := exp_gt_of_rat_sum (x := (23 / 5 : ℚ)) (a := 99) (by norm_num) (by decide +kernel)
    exact (by simpa using ht : (99 : ℝ) < exp (23 / 5)).trans (exp_strictMono hh)
  have hlog : (69 / 50 : ℝ) < log (harmonic 61 : ℝ) := by
    have ha : (69 / 50 : ℝ) < log (2 * 2) := by
      rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      linarith [log_two_gt_d9]
    exact ha.trans (log_lt_log (by norm_num) (by linarith : (2 * 2 : ℝ) < harmonic 61))
  change (11 / 5 : ℝ) < exp (harmonic 61 : ℝ) * log (harmonic 61 : ℝ) / 61
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 61)).2
  calc
    (11 / 5 : ℝ) * 61 < 99 * (69 / 50) := by norm_num
    _ < exp (harmonic 61 : ℝ) * (69 / 50) :=
      mul_lt_mul_of_pos_right he (by norm_num)
    _ ≤ exp (harmonic 61 : ℝ) * log (harmonic 61 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog.le (exp_nonneg _)

private theorem log_243_div_50_gt : (157 / 100 : ℝ) < log (243 / 50) := by
  have h1 := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 243 / 220)
  rw [show (243 / 50 : ℝ) = 2 * 2 * (11 / 10) * (243 / 220) by norm_num,
    log_mul (by norm_num : (2 * 2 * (11 / 10) : ℝ) ≠ 0)
      (by norm_num : (243 / 220 : ℝ) ≠ 0),
    log_mul (by norm_num : (2 * 2 : ℝ) ≠ 0) (by norm_num : (11 / 10 : ℝ) ≠ 0),
    log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  linarith [log_two_gt_d9]

private theorem bound_at_72 : (14 / 5 : ℝ) < normalizedHarmonicBound 72 := by
  have hh : (243 / 50 : ℝ) < (harmonic 72 : ℝ) := by
    have h : ((243 / 50 : ℚ) : ℝ) < (harmonic 72 : ℝ) :=
      Rat.cast_lt.mpr (by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h
  have he : (257 / 2 : ℝ) < exp (harmonic 72 : ℝ) := by
    have ht := exp_gt_of_rat_sum (x := (243 / 50 : ℚ)) (a := (257 / 2 : ℚ))
      (by norm_num) (by decide +kernel)
    exact (by simpa using ht : (257 / 2 : ℝ) < exp (243 / 50)).trans (exp_strictMono hh)
  have hlog : (157 / 100 : ℝ) < log (harmonic 72 : ℝ) :=
    log_243_div_50_gt.trans (log_lt_log (by norm_num) hh)
  change (14 / 5 : ℝ) < exp (harmonic 72 : ℝ) * log (harmonic 72 : ℝ) / 72
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 72)).2
  calc
    (14 / 5 : ℝ) * 72 < (257 / 2) * (157 / 100) := by norm_num
    _ < exp (harmonic 72 : ℝ) * (157 / 100) :=
      mul_lt_mul_of_pos_right he (by norm_num)
    _ ≤ exp (harmonic 72 : ℝ) * log (harmonic 72 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog.le (exp_nonneg _)

/-- **A least counterexample to the Kaneko–Lagarias inequality is superabundant.** Let
$\sigma(n)$ be the sum of the divisors of $n$, $H_n = 1 + \frac{1}{2} + \cdots + \frac{1}{n}$ the
$n$-th harmonic number and $\log$ the natural logarithm. Let $n_0 > 60$ be a natural number for
which the Kaneko–Lagarias inequality $\sigma(n_0) < e^{H_{n_0}} \log H_{n_0}$ fails, while
$\sigma(n) < e^{H_n} \log H_n$ holds for every natural number $n$ with $60 < n < n_0$. Then $n_0$
is superabundant: $\sigma(m)/m < \sigma(n_0)/n_0$ for every natural number $m$ with $1 \le m < n_0$.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Theorem 9 (`integers-2026-A86-thm-9`).
-/
public theorem least_kaneko_lagarias_counterexample_superabundant (n₀ : ℕ) (hn₀ : 60 < n₀)
    (hfail : ¬ (ArithmeticFunction.sigma 1 n₀ : ℝ) <
      exp (harmonic n₀ : ℝ) * log (harmonic n₀ : ℝ))
    (hleast : ∀ n : ℕ, 60 < n → n < n₀ →
      (ArithmeticFunction.sigma 1 n : ℝ) < exp (harmonic n : ℝ) * log (harmonic n : ℝ)) :
    ∀ m : ℕ, 1 ≤ m → m < n₀ →
      (ArithmeticFunction.sigma 1 m : ℝ) / m < (ArithmeticFunction.sigma 1 n₀ : ℝ) / n₀ := by
  have hnreal : (0 : ℝ) < n₀ := by exact_mod_cast (by omega : 0 < n₀)
  have hnmem : n₀ ∈ Set.Ici (1 : ℕ) := by simp only [Set.mem_Ici]; omega
  have hfail' : normalizedHarmonicBound n₀ ≤ (ArithmeticFunction.sigma 1 n₀ : ℝ) / n₀ :=
    (div_le_div_iff_of_pos_right hnreal).2 (le_of_not_gt hfail)
  have hn72 : 72 ≤ n₀ := by
    by_contra! h
    let i : Fin 11 := ⟨n₀ - 61, by omega⟩
    have hi : 61 + i.val = n₀ := by dsimp [i]; omega
    have hsmall := divisor_sum_next i
    rw [hi] at hsmall
    have hc : (5 : ℝ) * ArithmeticFunction.sigma 1 n₀ ≤ 11 * n₀ := by exact_mod_cast hsmall
    have hd : (ArithmeticFunction.sigma 1 n₀ : ℝ) / n₀ ≤ 11 / 5 :=
      (div_le_iff₀ hnreal).2 (by linarith)
    have hbound := bound_at_61.trans_le (normalizedHarmonicBound_mono (by decide) hnmem (by omega))
    exact (not_lt_of_ge (hfail'.trans hd)) hbound
  intro m hm hmn
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  by_cases h : m ≤ 60
  · have hc : (5 : ℝ) * ArithmeticFunction.sigma 1 m ≤ 14 * m := by
      exact_mod_cast divisor_sum_small ⟨m, by omega⟩
    have hd : (ArithmeticFunction.sigma 1 m : ℝ) / m ≤ 14 / 5 :=
      (div_le_iff₀ hmreal).2 (by linarith)
    have hbound := bound_at_72.trans_le (normalizedHarmonicBound_mono (by decide) hnmem hn72)
    exact hd.trans_lt (hbound.trans_le hfail')
  · have hm' : (ArithmeticFunction.sigma 1 m : ℝ) / m < normalizedHarmonicBound m :=
      (div_lt_div_iff_of_pos_right hmreal).2 (hleast m (by omega) hmn)
    exact hm'.trans_le ((normalizedHarmonicBound_mono hm hnmem hmn.le).trans hfail')

end MetaMathlibExt
