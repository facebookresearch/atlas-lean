/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.QuadraticForms.ReducedFormRowBoundsSummed
import MathlibExt.NumberTheory.QuadraticForms.ReducedFormValuesNearMinimum

/-!
# The values of a reduced form below `x`, summed

For `q(m, n) = a m² + b m n + c n²` with integers `|b| ≤ a ≤ c`, `a > 0` and `d = 4ac - b²`,
`∑_{n ≥ 1} ∑_m (x - q(m, n))_+ ≤ π (x² - d/4)_+/(2√d)` for every `x ≥ 0`.

With `N_q(t)` the number of `(m, n)`, `n ≥ 1`, with `q(m, n) ≤ t`, the left side is
`∫_0^x N_q(t) dt`, and for `x ≥ √d/2` the right side is `∫_{√d/2}^x πt/√d dt`. These two
identities are an interpretation; the theorem below does not state them.

## Proof

Put `ε = b/a`, `γ = c/a`, `D = d/a² = 4γ - ε²` and `y = x/a`, so that `q = a Q` with
`Q(m, n) = m² + ε m n + γ n²`; the claim becomes `Λ(y) = ∑ (y - Q)_+ ≤ π (y² - D/4)/(2√D)` for
`y ≥ γ` (below `γ`, `Λ(y) = 0`). For `y ≤ γ + 2` this is the bound near the minimum
(`MetaMathlibExt.tsum_tsum_max_sub_le_of_le_add_two`, after `m ↦ -m` if `ε < 0`). For `y ≥ γ + 2`,
summing the row bounds (`MetaMathlibExt.tsum_tsum_max_sub_sq_sub_le`) reduces it to
`(2/3) y^{3/2} ≥ √D y/8 + πy/(6√D) + (2ζ(3)/π³)√(y/D) + π√D/8`, with `ζ(3) ≤ ζ(2) = π²/6`: for
`y ≥ 3.5` from `3 ≤ D ≤ 4y`, and for `3 ≤ y ≤ 3.5` from `3 ≤ D ≤ 4(y - 2)`.
-/

@[expose] public section

namespace MetaMathlibExt

open Real

namespace ReducedFormValuesSum

-- `2ζ(3)/π³ ≤ 1/(3π)`, from `ζ(3) ≤ ζ(2) = π²/6`.
private theorem two_zeta_three_div_le :
    2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 ≤ 1 / (3 * π) := by
  have hs2 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have hs3 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
    simpa using h
  have hle : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 ≤ π ^ 2 / 6 := by
    rw [← hs2.tsum_eq]
    refine hs3.tsum_le_tsum (fun n => ?_) hs2.summable
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  have hπ := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hπ 2]

-- Condition (C): `√D y/8 + πy/(6√D) + k √(y/D) + π√D/8 ≤ (2/3) y^{3/2}` for `k ≤ 1/(3π)`,
-- `y ≥ γ + 2`, `γ ≥ 1` and `3 ≤ D ≤ 4γ`; with `s = √y` and `t = √D`.
private theorem condition_C {s t k γ : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1 / (3 * π)) (hγ : 1 ≤ γ)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hy : γ + 2 ≤ s ^ 2) (hD3 : 3 ≤ t ^ 2) (hDγ : t ^ 2 ≤ 4 * γ) :
    t * s ^ 2 / 8 + π * s ^ 2 / (6 * t) + k * s / t + π * t / 8 ≤ 2 / 3 * s ^ 3 := by
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have ht : 1.732 ≤ t := by nlinarith
  have hk' : k ≤ 0.1062 := by
    refine hk.trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hs3 : 1.732 ≤ s := by nlinarith
  -- the terms with `t` in the denominator
  have e1 : π * s ^ 2 / (6 * t) ≤ π * s ^ 2 / (6 * 1.732) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have e2 : k * s / t ≤ k * s / 1.732 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ht
  rcases le_total 3.5 (s ^ 2) with hbig | hsmall
  · -- Step 3: `t ≤ 2s`
    have hts : t ≤ 2 * s := by nlinarith
    have hs35 : 1.8708 ≤ s := by nlinarith
    have e3 : t * s ^ 2 / 8 ≤ s ^ 3 / 4 := by nlinarith
    have e4 : π * t / 8 ≤ π * s / 4 := by nlinarith
    have e5 : π * s ^ 2 / (6 * 1.732) ≤ 3.15 * s ^ 2 / (6 * 1.732) := by gcongr
    have e6 : k * s / 1.732 ≤ 0.1062 * s / 1.732 := by gcongr
    have e7 : π * s / 4 ≤ 3.15 * s / 4 := by gcongr
    have hin : 0 ≤ 5 / 12 * s ^ 2 - 3.15 * s / (6 * 1.732) - 0.1062 / 1.732 - 3.15 / 4 := by
      have h := mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1.8708)
        (by norm_num; linarith : (0 : ℝ) ≤ 5 / 12 * (s + 1.8708) - 3.15 / (6 * 1.732))
      norm_num at h ⊢
      nlinarith [h]
    have hfin := mul_nonneg hs0 hin
    have hexp : s * (5 / 12 * s ^ 2 - 3.15 * s / (6 * 1.732) - 0.1062 / 1.732 - 3.15 / 4) =
        5 / 12 * s ^ 3 - 3.15 * s ^ 2 / (6 * 1.732) - 0.1062 * s / 1.732 - 3.15 * s / 4 := by ring
    linarith
  · -- Step 4: `3 ≤ s² ≤ 3.5` and `t² ≤ 4(s² - 2) ≤ 6`
    have ht6 : t ≤ 2.4495 := by nlinarith
    have hs35 : s ≤ 1.8709 := by nlinarith
    have e3 : t * s ^ 2 / 8 ≤ 2.4495 * 3.5 / 8 := by nlinarith
    have e4 : π * t / 8 ≤ 3.15 * 2.4495 / 8 := by nlinarith
    have e5 : π * s ^ 2 / (6 * 1.732) ≤ 3.15 * 3.5 / (6 * 1.732) := by
      gcongr
    have e6 : k * s / 1.732 ≤ 0.1062 * 1.8709 / 1.732 := by
      gcongr
    have e7 : 2 / 3 * 1.732 ^ 3 ≤ 2 / 3 * s ^ 3 := by gcongr
    norm_num at e1 e2 e3 e4 e5 e6 e7 ⊢
    linarith

-- `Q(m, n) ≥ γ` for `n ≥ 1`, `|ε| ≤ 1` and `γ ≥ 1`.
private theorem le_Q {ε γ : ℝ} (hε : |ε| ≤ 1) (hγ : 1 ≤ γ) (m : ℤ) (k : ℕ) :
    γ ≤ (m : ℝ) ^ 2 + ε * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2 := by
  have hm : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs]
    have : (|m| : ℝ) = ((|m| : ℤ) : ℝ) := by push_cast; rfl
    rcases (abs_nonneg m).eq_or_lt with h | h
    · rw [this, ← h]; simp
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h
      nlinarith
  have hεm : -(|(m : ℝ)| * ((k : ℝ) + 1)) ≤ ε * m * ((k : ℝ) + 1) := by
    have : |ε * m| ≤ |(m : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hε
    nlinarith [neg_abs_le (ε * m), (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_add, mul_one, one_pow] at hεm ⊢
    linarith
  · have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hm2 : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
    have hn2 : (4 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (|(m : ℝ)| - ((k : ℝ) + 1) / 2),
      mul_le_mul_of_nonneg_left hn2 (by linarith : (0 : ℝ) ≤ γ - 1 / 4)]

end ReducedFormValuesSum

open ReducedFormValuesSum

/-- **The values of a reduced form below `x`, summed.** Let `q(m, n) = a m² + b m n + c n²` with
integers `|b| ≤ a ≤ c` (for instance a Gauss-reduced form) and `a > 0`, and let `d = 4ac - b²`.
Then for every `x ≥ 0`
$$\sum_{n \ge 1} \sum_{m \in \mathbb{Z}} \bigl(x - q(m, n)\bigr)_+ \le
  \frac{\pi}{2\sqrt d} \Bigl(x^2 - \frac d4\Bigr)_+,$$
where `x_+ = max x 0`. Here `n ≥ 1` is written `k + 1` for `k : ℕ`.

Source: recomputed; Oesterlé states the inequality and refers to the announced article [Oe] for it:
J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312) and §3.3, Exemples 1) (p. 316). -/
theorem tsum_tsum_max_sub_reducedForm_le {a b c : ℤ} (ha : 0 < a) (hba : |b| ≤ a) (hac : a ≤ c)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, ∑' m : ℤ,
        max (x - ((a : ℝ) * m ^ 2 + b * m * ((k : ℝ) + 1) + c * ((k : ℝ) + 1) ^ 2)) 0 ≤
      π / (2 * √(4 * (a : ℝ) * c - (b : ℝ) ^ 2)) *
        max (x ^ 2 - (4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 4) 0 := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  set ε : ℝ := b / a with hε
  set γ : ℝ := c / a with hγdef
  set y : ℝ := x / a with hydef
  set D : ℝ := 4 * γ - ε ^ 2 with hDdef
  have hε1 : |ε| ≤ 1 := by
    rw [hε, abs_div, abs_of_pos hA]
    exact (div_le_one hA).2 (by rw [← Int.cast_abs]; exact_mod_cast hba)
  have hγ1 : 1 ≤ γ := by
    rw [hγdef]; exact (le_div_iff₀ hA).2 (by rw [one_mul]; exact_mod_cast hac)
  have hε2 : ε ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ε]
  have hD3 : 3 ≤ D := by rw [hDdef]; linarith
  have hd' : (4 * (a : ℝ) * c - (b : ℝ) ^ 2) = (a : ℝ) ^ 2 * D := by
    rw [hDdef, hγdef, hε]; field_simp
  have hy0 : 0 ≤ y := div_nonneg hx hA.le
  -- scale by `a`
  have hterm : ∀ (k : ℕ) (m : ℤ),
      max (x - ((a : ℝ) * m ^ 2 + b * m * ((k : ℝ) + 1) + c * ((k : ℝ) + 1) ^ 2)) 0 =
        (a : ℝ) * max (y - ((m : ℝ) ^ 2 + ε * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2)) 0 := by
    intro k m
    rw [mul_max_of_nonneg _ _ hA.le, mul_zero]
    congr 1
    rw [hydef, hε, hγdef]; field_simp
  simp_rw [hterm, tsum_mul_left]
  rw [hd', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA.le,
    show x ^ 2 - (a : ℝ) ^ 2 * D / 4 = (a : ℝ) ^ 2 * (y ^ 2 - D / 4) by rw [hydef]; field_simp,
    show max ((a : ℝ) ^ 2 * (y ^ 2 - D / 4)) 0 = (a : ℝ) ^ 2 * max (y ^ 2 - D / 4) 0 by
      rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]]
  rw [show π / (2 * ((a : ℝ) * √D)) * ((a : ℝ) ^ 2 * max (y ^ 2 - D / 4) 0) =
    (a : ℝ) * (π / (2 * √D) * max (y ^ 2 - D / 4) 0) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  set Λ := ∑' k : ℕ, ∑' m : ℤ,
    max (y - ((m : ℝ) ^ 2 + ε * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2)) 0
  have hπ := Real.pi_pos
  have hsD : 0 < √D := Real.sqrt_pos.2 (by linarith)
  rcases lt_or_ge y γ with hyγ | hyγ
  · -- below `γ` every term vanishes
    have : Λ = 0 := by
      refine (tsum_congr fun k => ?_).trans tsum_zero
      refine (tsum_congr fun m => max_eq_right ?_).trans tsum_zero
      linarith [le_Q hε1 hγ1 m k]
    rw [this]; positivity
  have hP : max (y ^ 2 - D / 4) 0 = y ^ 2 - D / 4 := max_eq_left (by nlinarith)
  rw [hP]
  rcases le_or_gt y (γ + 2) with hy2 | hy2
  · -- near the minimum, after `m ↦ -m` if `ε < 0`
    have hsym : Λ = ∑' k : ℕ, ∑' m : ℤ,
        max (y - ((m : ℝ) ^ 2 + |ε| * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2)) 0 := by
      rcases le_total 0 ε with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        refine tsum_congr fun k => ?_
        rw [← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun m => ?_
        simp only [Equiv.neg_apply, Int.cast_neg]
        ring_nf
    have h3b := tsum_tsum_max_sub_le_of_le_add_two (abs_nonneg ε) hε1 hγ1 hyγ hy2
    rw [sq_abs] at h3b
    rw [hsym]; exact h3b
  · -- above `γ + 2`: summing the row bounds and condition (C)
    have hrows := tsum_tsum_max_sub_sq_sub_le ε (D := D) (by linarith) hy0
    have hQ : ∀ (k : ℕ) (m : ℤ), y - ((m : ℝ) ^ 2 + ε * m * ((k : ℝ) + 1) + γ * ((k : ℝ) + 1) ^ 2) =
        y - ((m : ℝ) + ε * ((k : ℝ) + 1) / 2) ^ 2 - D * ((k : ℝ) + 1) ^ 2 / 4 := fun k m => by
      rw [hDdef]; ring
    simp_rw [← hQ] at hrows
    refine hrows.trans ?_
    set s := √y with hs
    set t := √D with ht
    have hss : s ^ 2 = y := Real.sq_sqrt hy0
    have htt : t ^ 2 = D := Real.sq_sqrt (by linarith)
    have hyD : √(y / D) = s / t := Real.sqrt_div' _ (by linarith)
    have hC := condition_C (k := 2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3)
      (by positivity) two_zeta_three_div_le hγ1 (Real.sqrt_nonneg y) (Real.sqrt_nonneg D)
      (by rw [hss]; linarith) (by rw [htt]; exact hD3) (by rw [htt, hDdef]; nlinarith)
    rw [hyD, ← hss, ← htt]
    have ht0 : 0 < t := hsD
    have key : π * (s ^ 2) ^ 2 / (2 * t) - 2 / 3 * s ^ 3 + t * s ^ 2 / 8 + π * s ^ 2 / (6 * t) +
        2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 * (s / t) -
        π / (2 * t) * ((s ^ 2) ^ 2 - t ^ 2 / 4) =
        t * s ^ 2 / 8 + π * s ^ 2 / (6 * t) +
          2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 * s / t + π * t / 8 - 2 / 3 * s ^ 3 := by
      field_simp; ring
    linarith [key]


end MetaMathlibExt
