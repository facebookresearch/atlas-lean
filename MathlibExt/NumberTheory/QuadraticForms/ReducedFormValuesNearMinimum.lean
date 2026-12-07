/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The values of a reduced form just above its minimum

Let `0 ≤ ε ≤ 1`, `γ ≥ 1`, `D = 4γ - ε²` and `Q(m, n) = m² + ε m n + γ n²`. For `γ ≤ y ≤ γ + 2`,
the sum `∑_{n ≥ 1} ∑_m (y - Q(m, n))_+` is at most `π (y² - D/4) / (2√D)`.

## Proof

Put `s = y - γ ∈ [0, 2]`. The rows `n ≥ 2` vanish, as `Q(m, n) ≥ D n²/4 ≥ γ + 2`, and in row `1`
only `m = 0, ±1` contribute, so the sum is `s + (s - 1 + ε)_+ + (s - 1 - ε)_+`. With `t = √γ ≥ 1`
and `√D ≤ 2t`, the right side is at least `π (s² + 2s + ε²/4)/4`, because
`(t² + s)² - t² + ε²/4 - t (s² + 2s + ε²/4) = (t - 1)(t²(t + 1) + 2st - s² - ε²/4) ≥ 0`. The three
cases `s ≤ 1 - ε`, `1 - ε ≤ s ≤ 1 + ε` and `s ≥ 1 + ε` are quadratic inequalities in `s`, with
`3.14 < π < 3.15`.
-/

@[expose] public section

namespace MetaMathlibExt

open Real

namespace ReducedFormNearMinimum

-- In row `1`, the terms `|m| ≥ 2` vanish.
private theorem row_one_term_eq_zero {ε γ y : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hy2 : y ≤ γ + 2)
    {m : ℤ} (hm : m ∉ ({-1, 0, 1} : Finset ℤ)) :
    max (y - ((m : ℝ) ^ 2 + ε * m * ((0 : ℕ) + 1 : ℝ) + γ * ((0 : ℕ) + 1 : ℝ) ^ 2)) 0 = 0 := by
  have h2 : 2 ≤ |m| := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases le_or_gt 0 m with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have h2' : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h2
  have hsq : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
  have hεm : -|(m : ℝ)| ≤ ε * m := by
    nlinarith [abs_nonneg (m : ℝ), neg_abs_le (m : ℝ), le_abs_self (m : ℝ)]
  refine max_eq_right ?_
  push_cast
  nlinarith

-- The rows `n ≥ 2` vanish.
private theorem row_term_eq_zero {ε γ y : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ : 1 ≤ γ)
    (hy2 : y ≤ γ + 2) {k : ℕ} (hk : k ≠ 0) (m : ℤ) :
    max (y - ((m : ℝ) ^ 2 + ε * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2)) 0 = 0 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  refine max_eq_right ?_
  -- `Q = (m + ε n/2)² + (4γ - ε²) n²/4 ≥ (4γ - 1) ≥ γ + 2` for `n = k + 1 ≥ 2`.
  have hQ : (m : ℝ) ^ 2 + ε * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2 =
      ((m : ℝ) + ε * ((k : ℝ) + 1) / 2) ^ 2 + (4 * γ - ε ^ 2) * ((k : ℝ) + 1) ^ 2 / 4 := by ring
  have hn : (4 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hD : 0 ≤ 4 * γ - ε ^ 2 - 3 := by nlinarith
  nlinarith [sq_nonneg ((m : ℝ) + ε * ((k : ℝ) + 1) / 2)]

-- The lower bound `π (s² + 2s + ε²/4)/4` for the right side.
private theorem rhs_ge {ε γ y : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ : 1 ≤ γ) (hy0 : γ ≤ y)
    (hy2 : y ≤ γ + 2) :
    π / 4 * ((y - γ) ^ 2 + 2 * (y - γ) + ε ^ 2 / 4) ≤
      π / (2 * √(4 * γ - ε ^ 2)) * (y ^ 2 - (4 * γ - ε ^ 2) / 4) := by
  set s := y - γ with hs
  set t := √γ with ht
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.2 hγ
  have htt : t ^ 2 = γ := Real.sq_sqrt (by linarith)
  have hDpos : 0 < 4 * γ - ε ^ 2 := by nlinarith
  have hsD : √(4 * γ - ε ^ 2) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsDpos : 0 < √(4 * γ - ε ^ 2) := Real.sqrt_pos.2 hDpos
  have hy : y = t ^ 2 + s := by rw [htt, hs]; ring
  have hnum : 0 ≤ y ^ 2 - (4 * γ - ε ^ 2) / 4 := by nlinarith
  -- the polynomial identity and the sign of its second factor
  have hfac : 0 ≤ (t - 1) * (t ^ 2 * (t + 1) + 2 * s * t - s ^ 2 - ε ^ 2 / 4) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have key : t * ((y - γ) ^ 2 + 2 * (y - γ) + ε ^ 2 / 4) ≤ y ^ 2 - (4 * γ - ε ^ 2) / 4 := by
    rw [hy, ← htt]
    nlinarith
  rw [show π / (2 * √(4 * γ - ε ^ 2)) * (y ^ 2 - (4 * γ - ε ^ 2) / 4) =
    π * (y ^ 2 - (4 * γ - ε ^ 2) / 4) / (2 * √(4 * γ - ε ^ 2)) by ring,
    le_div_iff₀ (by positivity)]
  have hπ := Real.pi_pos
  calc π / 4 * ((y - γ) ^ 2 + 2 * (y - γ) + ε ^ 2 / 4) * (2 * √(4 * γ - ε ^ 2))
      ≤ π / 4 * ((y - γ) ^ 2 + 2 * (y - γ) + ε ^ 2 / 4) * (2 * (2 * t)) := by
        gcongr
    _ = π * (t * ((y - γ) ^ 2 + 2 * (y - γ) + ε ^ 2 / 4)) := by ring
    _ ≤ π * (y ^ 2 - (4 * γ - ε ^ 2) / 4) := by gcongr

-- `s + (s - 1 + ε)_+ + (s - 1 - ε)_+ ≤ π (s² + 2s + ε²/4)/4` for `0 ≤ s ≤ 2`.
private theorem three_terms_le {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hs0 : 0 ≤ s) :
    s + max (s - 1 + ε) 0 + max (s - 1 - ε) 0 ≤ π / 4 * (s ^ 2 + 2 * s + ε ^ 2 / 4) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  rcases le_total (s - 1 + ε) 0 with ha | ha <;> rcases le_total (s - 1 - ε) 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    nlinarith [sq_nonneg ε, sq_nonneg s]
  · -- impossible unless `ε = 0`; then it is the next case
    rw [max_eq_right ha, max_eq_left hb]
    nlinarith [sq_nonneg ε, sq_nonneg s]
  · rw [max_eq_left ha, max_eq_right hb]
    -- `π (T - (2s - 1 + ε)) = (π s/2 + (π/2 - 2))² + π c - (π/2 - 2)²` with `c ≥ π/16`
    have hc : π / 16 ≤ 1 - ε + π * ε ^ 2 / 16 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε)
        (by nlinarith : (0 : ℝ) ≤ 1 - π * (1 + ε) / 16)]
    have hpc := mul_le_mul_of_nonneg_left hc Real.pi_pos.le
    have hgap : (π / 2 - 2) ^ 2 ≤ π * (π / 16) := by nlinarith
    have key : 0 ≤ π * (π / 4 * (s ^ 2 + 2 * s + ε ^ 2 / 4) - (s + (s - 1 + ε) + 0)) := by
      nlinarith [sq_nonneg (π * s / 2 + (π / 2 - 2))]
    have := (mul_nonneg_iff_of_pos_left Real.pi_pos).1 key
    linarith
  · rw [max_eq_left ha, max_eq_left hb]
    have hgap : (π / 2 - 3) ^ 2 ≤ 2 * π := by nlinarith
    have key : 0 ≤ π * (π / 4 * (s ^ 2 + 2 * s + ε ^ 2 / 4) - (s + (s - 1 + ε) + (s - 1 - ε))) := by
      nlinarith [sq_nonneg (π * s / 2 + (π / 2 - 3)), mul_nonneg Real.pi_pos.le (sq_nonneg ε),
        mul_nonneg (mul_nonneg Real.pi_pos.le Real.pi_pos.le) (sq_nonneg ε)]
    have := (mul_nonneg_iff_of_pos_left Real.pi_pos).1 key
    linarith

end ReducedFormNearMinimum

open ReducedFormNearMinimum

/-- **The values of a reduced form just above its minimum.** Let `0 ≤ ε ≤ 1` and `γ ≥ 1`, put
`D = 4γ - ε²` and `Q(m, n) = m² + ε m n + γ n²`. Then for `γ ≤ y ≤ γ + 2`
$$\sum_{n \ge 1} \sum_{m \in \mathbb{Z}} \bigl(y - Q(m, n)\bigr)_+ \le
  \frac{\pi}{2\sqrt D} \Bigl(y^2 - \frac D4\Bigr),$$
where `x_+ = max x 0`. Here `n ≥ 1` is written `k + 1` for `k : ℕ`.

Source: recomputed; it is the case `y ≤ γ + 2` in the proof of Oesterlé's first example,
*Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631,
Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof the exposé defers to
the announced article [Oe]. -/
theorem tsum_tsum_max_sub_le_of_le_add_two {ε γ y : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ : 1 ≤ γ)
    (hy0 : γ ≤ y) (hy2 : y ≤ γ + 2) :
    ∑' k : ℕ, ∑' m : ℤ,
        max (y - ((m : ℝ) ^ 2 + ε * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2)) 0 ≤
      π / (2 * √(4 * γ - ε ^ 2)) * (y ^ 2 - (4 * γ - ε ^ 2) / 4) := by
  rw [tsum_eq_single 0 fun k hk => by simp [row_term_eq_zero hε0 hε1 hγ hy2 hk]]
  rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) fun m hm => by
    simpa using row_one_term_eq_zero hε0 hε1 hy2 hm]
  have hsum : ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
      max (y - ((m : ℝ) ^ 2 + ε * m * (((0 : ℕ) : ℝ) + 1) + γ * (((0 : ℕ) : ℝ) + 1) ^ 2)) 0 =
        (y - γ) + max ((y - γ) - 1 + ε) 0 + max ((y - γ) - 1 - ε) 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    rw [max_eq_left (show (0 : ℝ) ≤ y - (0 ^ 2 + ε * 0 * (0 + 1) + γ * (0 + 1) ^ 2) by
      simp; linarith)]
    ring_nf
  rw [hsum]
  exact (three_terms_le hε0 hε1 (by linarith)).trans (rhs_ge hε0 hε1 hγ hy0 hy2)

end MetaMathlibExt
