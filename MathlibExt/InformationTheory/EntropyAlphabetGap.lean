/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.InformationTheory.HammingBallVolume
import MathlibExt.InformationTheory.Pinsker

/-!
# Alphabet size and the normalized entropy gap

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Proposition 3.3.4, p. 64, gives an asymptotic alphabet
threshold for small $\varepsilon$. The attained maximum of the normalized gap and the exact
finite threshold are derived here.
-/

namespace InformationTheory

open Set Real

private lemma mul_log_ratio (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x * log (x / y) = x * log x - x * log y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hy, mul_sub]

/-- **Maximum normalized entropy gap.** For an integer $q\ge2$, define $h(p)=p\ln(q-1)-p\ln
p-(1-p)\ln(1-p)$, with $0\ln0=0$, and put $H_q=h/\ln q$. On $0\le p\le1-1/q$, the gap
$H_q(p)-p$ attains its maximum $\log_q(2-1/q)$ only at $p=(q-1)/(2q-1)$, a positive point in
this interval.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Proposition 3.3.4, p. 64 (alphabet growth; the exact maximum
refines that comparison). -/
public theorem normalized_qaryEntropy_gap_max {q : ℕ} (hq : 2 ≤ q) :
    let z := ((q : ℝ) - 1) / (2 * q - 1)
    let gap := fun p ↦ qaryEntropy q p / log q - p
    let C := logb q (2 - 1 / (q : ℝ))
    z ∈ Ioc 0 (1 - 1 / (q : ℝ)) ∧ gap z = C ∧
      ∀ p ∈ Icc 0 (1 - 1 / (q : ℝ)), gap p ≤ C ∧ (gap p = C ↔ p = z) := by
  intro z gap C
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hq₁ : 0 < (q : ℝ) - 1 := by linarith
  have hd : 0 < 2 * (q : ℝ) - 1 := by linarith
  have hlog : 0 < log (q : ℝ) := log_pos (by linarith)
  have hz : 0 < z := div_pos hq₁ hd
  have hz₁ : z < 1 := (div_lt_one hd).mpr (by linarith)
  have hub : z ≤ 1 - 1 / (q : ℝ) := by
    rw [show 1 - 1 / (q : ℝ) = (q - 1) / q by field_simp]
    exact div_le_div_of_nonneg_left hq₁.le hq₀ (by linarith)
  have hzc : 1 - z = (q : ℝ) / (2 * q - 1) := by
    rw [eq_div_iff hd.ne', sub_mul, one_mul,
      show z * (2 * (q : ℝ) - 1) = (q : ℝ) - 1 from div_mul_cancel₀ _ hd.ne']
    ring
  have hc : 2 - 1 / (q : ℝ) = (2 * q - 1) / q := by field_simp
  -- The loss relative to the maximum, in nats, is binary relative entropy.
  have hdiff (p : ℝ) : (C - gap p) * log q =
      p * log (p / z) + (1 - p) * log ((1 - p) / (1 - z)) := by
    rw [mul_log_ratio p hz.ne', mul_log_ratio (1 - p) (sub_pos.mpr hz₁).ne']
    simp only [C, gap, logb, sub_mul, div_mul_cancel₀ _ hlog.ne',
      hzc, z, hc, log_div hq₀.ne' hd.ne', log_div hd.ne' hq₀.ne', log_div hq₁.ne' hd.ne',
      MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq]
    ring
  have hmax : gap z = C := by
    have h := hdiff z
    rw [div_self hz.ne', div_self (sub_pos.mpr hz₁).ne', log_one, mul_zero, mul_zero, add_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hlog.ne')).symm
  refine ⟨⟨hz, hub⟩, hmax, fun p hp ↦ ?_⟩
  have h := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc hp.1
    (hp.2.trans (sub_le_self _ (by positivity))) hz hz₁
  rw [← hdiff] at h
  rcases eq_or_ne p z with rfl | hne
  · simp [hmax]
  · have hlt : gap p < C := sub_pos.mp (pos_of_mul_pos_left
        ((mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).trans_le h) hlog.le)
    exact ⟨hlt.le, iff_of_false hlt.ne hne⟩

/-- **Uniform entropy-gap criterion.** Fix an integer $q\ge2$ and a real tolerance $\varepsilon$.
Let $h(p)=p\ln(q-1)-p\ln p-(1-p)\ln(1-p)$, with $0\ln0=0$, and write $H_q=h/\ln q$. The
inequality $H_q(p)-p\le\varepsilon$ holds throughout $[0,1-1/q]$ exactly when
$\ln(2-1/q)\le\varepsilon\ln q$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Proposition 3.3.4, p. 64, characterizes exponential growth
for small $\varepsilon$; the exact finite equivalence $\ln(2-1/q)\le\varepsilon\ln q$ on the
closed interval is proved here. -/
public theorem normalized_qaryEntropy_uniform_gap_iff {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} :
    (∀ p ∈ Icc 0 (1 - 1 / (q : ℝ)), qaryEntropy q p / log q - p ≤ ε) ↔
      log (2 - 1 / (q : ℝ)) ≤ ε * log q := by
  obtain ⟨hz, hmax, hall⟩ := normalized_qaryEntropy_gap_max hq
  have hlog : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  rw [← div_le_iff₀ hlog]
  constructor
  · intro h
    exact hmax.ge.trans (h _ ⟨hz.1.le, hz.2⟩)
  · intro h p hp
    exact (hall p hp).1.trans h

/-- **Alphabet threshold for a uniform entropy gap.** Let $q\ge2$ be an integer and
$\varepsilon>0$. Define $h(p)=p\ln(q-1)-p\ln p-(1-p)\ln(1-p)$, with $0\ln0=0$ and $H_q=h/\ln
q$. If $H_q(p)-p\le\varepsilon$ at every $p\in[0,1-1/q]$, then $q\ge(3/2)^{1/\varepsilon}$.
Conversely, $q\ge2^{1/\varepsilon}$ suffices for this uniform bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Proposition 3.3.4 and its proof, p. 64, give the
exponential order for small $\varepsilon$ and already show that $q\ge 2^{1/\varepsilon}$
suffices. The explicit necessary bound $q\ge(3/2)^{1/\varepsilon}$ for every positive tolerance
is derived here. -/
public theorem normalized_qaryEntropy_gap_exponential_bounds {q : ℕ} (hq : 2 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    let U := ∀ p ∈ Icc 0 (1 - 1 / (q : ℝ)), qaryEntropy q p / log q - p ≤ ε
    (U → exp (log (3 / 2) / ε) ≤ q) ∧ (exp (log 2 / ε) ≤ q → U) := by
  intro U
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hlow : (3 : ℝ) / 2 ≤ 2 - 1 / (q : ℝ) := by
    have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) two_pos hq₂
    linarith
  have h₁ := log_le_log (by norm_num : 0 < (3 : ℝ) / 2) hlow
  have h₂ := log_le_log ((by norm_num : 0 < (3 : ℝ) / 2).trans_le hlow)
    (sub_le_self 2 (one_div_pos.mpr hq₀).le)
  constructor
  · intro h
    apply (le_log_iff_exp_le hq₀).mp
    apply (div_le_iff₀ hε).mpr
    linarith [h₁.trans ((normalized_qaryEntropy_uniform_gap_iff hq).mp h)]
  · intro h
    apply (normalized_qaryEntropy_uniform_gap_iff hq).mpr
    have := (div_le_iff₀ hε).mp ((le_log_iff_exp_le hq₀).mpr h)
    linarith

end InformationTheory
