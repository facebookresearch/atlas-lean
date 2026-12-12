/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Beukers's logarithmic double integral

`MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.beukersLogIntegrand` is the
logarithmic integrand on the open unit square.

## Main results

`MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.beukersLogDoubleIntegral_eq_and_denominator`
gives integrability, both integral evaluations, and the rational denominator bound.

The private lemmas organize the proof:

* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.integrand_bound`
  bounds the integrand by an integrable logarithmic function.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.integrand_integrable`
  proves integrability on the open unit square.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.logarithmic_moment`
  evaluates the weighted logarithmic moments.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.geometric_expansion`
  expands the integrand as a geometric series.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.hasSum_integrals`
  exchanges that series with integration.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.integral_term`
  evaluates the separated terms.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.zeta_three`
  identifies the reciprocal cube series.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.diagonal_series`
  evaluates its diagonal tail.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.off_diagonal_series`
  evaluates the off-diagonal series by subtraction of tails.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.series_value`
  combines the two cases.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.reciprocal_den_dvd`
  bounds the denominators of reciprocal squares.
* `MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.rational_value`
  proves positivity and the denominator bound for the finite expression.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*, Bulletin of
the London Mathematical Society 11 (1979), no. 3, pp. 268–272, Lemma 2,
https://doi.org/10.1112/blms/11.3.268.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted

noncomputable def beukersLogIntegrand (r s : ℕ) (x y : ℝ) : ℝ :=
  (-Real.log (x * y)) * x ^ r * y ^ s / (1 - x * y)

private theorem integrand_bound (r s : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    ‖beukersLogIntegrand r s x y‖ ≤ 1 - Real.log x - Real.log y := by
  have ht0 : 0 < x * y := mul_pos hx.1 hy.1
  have ht1 : x * y < 1 := by
    calc
      x * y < x * 1 := mul_lt_mul_of_pos_left hy.2 hx.1
      _ = x := mul_one x
      _ < 1 := hx.2
  have hlog : Real.log (x * y) ≤ 0 := Real.log_nonpos ht0.le ht1.le
  have hpow : x ^ r * y ^ s ≤ 1 := by
    calc
      x ^ r * y ^ s ≤ 1 * 1 := mul_le_mul
        (pow_le_one₀ hx.1.le hx.2.le) (pow_le_one₀ hy.1.le hy.2.le)
        (pow_nonneg hy.1.le _) (by norm_num)
      _ = 1 := by ring
  have hpos : 0 ≤ beukersLogIntegrand r s x y := by
    unfold beukersLogIntegrand
    exact div_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hlog)
      (pow_nonneg hx.1.le _)) (pow_nonneg hy.1.le _)) (sub_pos.mpr ht1).le
  rw [Real.norm_of_nonneg hpos]
  have hlogbound := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
  rw [Real.log_inv] at hlogbound
  have hcancel : (x * y)⁻¹ * (x * y) = 1 := inv_mul_cancel₀ ht0.ne'
  have hmul := (mul_le_mul_of_nonneg_right hlogbound ht0.le)
  have hbound : -Real.log (x * y) / (1 - x * y) ≤ 1 - Real.log (x * y) := by
    apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
    nlinarith
  calc
    beukersLogIntegrand r s x y ≤ -Real.log (x * y) / (1 - x * y) := by
      unfold beukersLogIntegrand
      apply div_le_div_of_nonneg_right _ (sub_pos.mpr ht1).le
      nlinarith [neg_nonneg.mpr hlog]
    _ ≤ 1 - Real.log (x * y) := hbound
    _ = 1 - Real.log x - Real.log y := by
      rw [Real.log_mul hx.1.ne' hy.1.ne']
      ring

private theorem integrand_integrable (r s : ℕ) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => beukersLogIntegrand r s p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hlog : MeasureTheory.IntegrableOn Real.log (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.mono_set
      Set.Ioo_subset_Ioc_self
  have hone : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    (continuous_const.intervalIntegrable (a := (0 : ℝ)) (b := 1)).1.mono_set
      Set.Ioo_subset_Ioc_self
  have hb : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => 1 - Real.log p.1 - Real.log p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict]
    convert ((hone.mul_prod hone).sub (hlog.mul_prod hone)).sub (hone.mul_prod hlog) using 1
    ext p
    simp only [Pi.sub_apply, one_mul, mul_one]
  apply hb.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    have hx := hp.1
    have hy := hp.2
    have ht0 : p.1 * p.2 ≠ 0 := mul_ne_zero hx.1.ne' hy.1.ne'
    have ht1 : 1 - p.1 * p.2 ≠ 0 := by
      have : p.1 * p.2 < 1 := by
        calc
          p.1 * p.2 < p.1 * 1 := mul_lt_mul_of_pos_left hy.2 hx.1
          _ = p.1 := mul_one _
          _ < 1 := hx.2
      exact (sub_pos.mpr this).ne'
    unfold beukersLogIntegrand
    exact (((continuousAt_fst.mul continuousAt_snd).log ht0).neg.mul
      (continuousAt_fst.pow r) |>.mul (continuousAt_snd.pow s) |>.div
      (continuousAt_const.sub (continuousAt_fst.mul continuousAt_snd)) ht1).continuousWithinAt
  · filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact integrand_bound r s p.1 p.2 hp.1 hp.2

private theorem logarithmic_moment (n : ℕ) :
    (∫ x in (0 : ℝ)..1, Real.log x * x ^ n) = -1 / (n + 1 : ℝ) ^ 2 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  let f : ℝ → ℝ := fun x =>
    Real.log x * x ^ (n + 1) / (n + 1 : ℝ) - x ^ (n + 1) / (n + 1 : ℝ) ^ 2
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (Real.log x * x ^ n) x := by
    intro x hx
    have hd := (((Real.hasDerivAt_log hx.1.ne').mul (hasDerivAt_pow (n + 1) x)).div_const
      (n + 1 : ℝ)).sub ((hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℝ) ^ 2))
    convert hd using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hx.1.ne', hn]
    ring
  have hp : Filter.Tendsto (fun x : ℝ => x ^ (n + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (continuous_pow (n + 1)).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
  have hl : Filter.Tendsto (fun x : ℝ => Real.log x * x ^ (n + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_log_mul_rpow_nhdsGT_zero (by positivity : 0 < ((n + 1 : ℕ) : ℝ))
  have hf0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_div, sub_zero] using
      (hl.div_const (n + 1 : ℝ)).sub (hp.div_const ((n + 1 : ℝ) ^ 2))
  have hf1 : Filter.Tendsto f (nhdsWithin 1 (Set.Iio 1))
      (nhds (-1 / (n + 1 : ℝ) ^ 2)) := by
    have hc : ContinuousAt f 1 := by dsimp [f]; fun_prop (disch := norm_num)
    have he : f 1 = -1 / (n + 1 : ℝ) ^ 2 := by simp [f, neg_div]
    rw [← he]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable (fun x : ℝ => Real.log x * x ^ n)
      MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn (continuous_pow n).continuousOn
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (0 : ℝ) < 1) hderiv hint hf0 hf1

private theorem geometric_expansion (r s : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    HasSum (fun n : ℕ => (-Real.log (x * y)) * x ^ (r + n) * y ^ (s + n))
      (beukersLogIntegrand r s x y) := by
  have ht0 : 0 ≤ x * y := mul_nonneg hx.1.le hy.1.le
  have ht1 : x * y < 1 := by
    calc
      x * y < x * 1 := mul_lt_mul_of_pos_left hy.2 hx.1
      _ = x := mul_one x
      _ < 1 := hx.2
  convert (hasSum_geometric_of_lt_one ht0 ht1).mul_left
    ((-Real.log (x * y)) * x ^ r * y ^ s) using 1
  · ext n
    simp only [pow_add, mul_pow]
    ring
  · simp only [beukersLogIntegrand, div_eq_mul_inv]

private theorem hasSum_integrals (r s : ℕ) :
    HasSum (fun n : ℕ => ∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
      (-Real.log (p.1 * p.2)) * p.1 ^ (r + n) * p.2 ^ (s + n))
      (∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
        beukersLogIntegrand r s p.1 p.2) := by
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (bound := fun n (p : ℝ × ℝ) => (-Real.log (p.1 * p.2)) * (p.1 * p.2) ^ n)
  · intro n
    exact (((measurable_fst.mul measurable_snd).log.neg.mul (measurable_fst.pow_const (r + n))).mul
      (measurable_snd.pow_const (s + n))).aestronglyMeasurable
  · intro n
    filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have ht0 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2.1
    have ht1 : p.1 * p.2 < 1 := by
      calc
        p.1 * p.2 < p.1 * 1 := mul_lt_mul_of_pos_left hp.2.2 hp.1.1
        _ = p.1 := mul_one _
        _ < 1 := hp.1.2
    have hl : 0 ≤ -Real.log (p.1 * p.2) :=
      neg_nonneg.mpr (Real.log_nonpos ht0.le ht1.le)
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg hl (pow_nonneg hp.1.1.le _)) (pow_nonneg hp.2.1.le _))]
    simp only [pow_add, mul_pow]
    have hpow : p.1 ^ r * p.2 ^ s ≤ 1 := by
      calc
        p.1 ^ r * p.2 ^ s ≤ 1 * 1 := mul_le_mul
          (pow_le_one₀ hp.1.1.le hp.1.2.le) (pow_le_one₀ hp.2.1.le hp.2.2.le)
          (pow_nonneg hp.2.1.le _) (by norm_num)
        _ = 1 := by ring
    nlinarith [mul_nonneg hl (mul_nonneg (pow_nonneg hp.1.1.le n)
      (pow_nonneg hp.2.1.le n)), mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hl (mul_nonneg (pow_nonneg hp.1.1.le n) (pow_nonneg hp.2.1.le n)))]
  · filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    simpa only [pow_zero, mul_one, zero_add, mul_pow, mul_assoc] using
      (geometric_expansion 0 0 p.1 p.2 hp.1 hp.2).summable
  · apply (integrand_integrable 0 0).congr
    filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    simpa only [pow_zero, mul_one, zero_add, mul_pow, mul_assoc] using
      (geometric_expansion 0 0 p.1 p.2 hp.1 hp.2).tsum_eq.symm
  · filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact geometric_expansion r s p.1 p.2 hp.1 hp.2

private theorem integral_term (a b : ℕ) :
    (∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
      (-Real.log (p.1 * p.2)) * p.1 ^ a * p.2 ^ b) =
      1 / ((a + 1 : ℝ) ^ 2 * (b + 1 : ℝ)) +
        1 / ((a + 1 : ℝ) * (b + 1 : ℝ) ^ 2) := by
  have hp (k : ℕ) : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ k)
      (Set.Ioo (0 : ℝ) 1) :=
    ((continuous_pow k).intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self
  have hl (k : ℕ) : MeasureTheory.IntegrableOn (fun x : ℝ => -Real.log x * x ^ k)
      (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.intervalIntegrable_log'.neg.mul_continuousOn
      (continuous_pow k).continuousOn).1.mono_set Set.Ioo_subset_Ioc_self
  have hA := (hl a).mul_prod (hp b)
  have hB := (hp a).mul_prod (hl b)
  rw [MeasureTheory.Measure.volume_eq_prod]
  calc
    _ = ∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
        (-Real.log p.1 * p.1 ^ a) * p.2 ^ b +
          p.1 ^ a * (-Real.log p.2 * p.2 ^ b) := by
      apply MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      dsimp only
      rw [Real.log_mul hp.1.1.ne' hp.2.1.ne']
      ring
    _ = _ := by
      rw [MeasureTheory.Measure.prod_restrict] at hA hB
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_add hA hB,
        MeasureTheory.setIntegral_prod_mul (fun x : ℝ => -Real.log x * x ^ a)
          (fun y : ℝ => y ^ b),
        MeasureTheory.setIntegral_prod_mul (fun x : ℝ => x ^ a)
          (fun y : ℝ => -Real.log y * y ^ b)]
      simp_rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), neg_mul,
        intervalIntegral.integral_neg, logarithmic_moment, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        div_eq_mul_inv, mul_inv, one_mul]
      ring

private theorem zeta_three :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) (riemannZeta (3 : ℂ)).re := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have he : (riemannZeta (3 : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
    calc
      _ = (∑' n : ℕ, (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)).re := by
        congr 1
        have hz := zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)
        norm_num only [Nat.cast_ofNat] at hz
        rw [hz]
        apply tsum_congr
        intro n
        push_cast
        rfl
      _ = _ := by rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [he]
  exact hs.hasSum

private theorem diagonal_series (r : ℕ) :
    HasSum (fun n : ℕ =>
      1 / ((r + n + 1 : ℝ) ^ 2 * (r + n + 1 : ℝ)) +
        1 / ((r + n + 1 : ℝ) * (r + n + 1 : ℝ) ^ 2))
      (2 * ((riemannZeta (3 : ℂ)).re -
        ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 3)) := by
  have hf : (∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 3) =
      ∑ m ∈ Finset.range (r + 1), (1 : ℝ) / (m : ℝ) ^ 3 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
    simp
  have h := ((hasSum_nat_add_iff' (r + 1)).mpr zeta_three).mul_left 2
  convert h using 1
  · ext n
    push_cast
    ring
  · rw [hf]

private theorem off_diagonal_series (u v : ℕ) (huv : u < v) :
    HasSum (fun n : ℕ =>
      1 / ((u + n + 1 : ℝ) ^ 2 * (v + n + 1 : ℝ)) +
        1 / ((u + n + 1 : ℝ) * (v + n + 1 : ℝ) ^ 2))
      ((1 : ℝ) / ((v - u : ℕ) : ℝ) *
        ∑ m ∈ Finset.Icc (u + 1) v, (1 : ℝ) / (m : ℝ) ^ 2) := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hf : (∑ m ∈ Finset.Icc (u + 1) v, (1 : ℝ) / (m : ℝ) ^ 2) =
      (∑ m ∈ Finset.range (v + 1), (1 : ℝ) / (m : ℝ) ^ 2) -
        ∑ m ∈ Finset.range (u + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
  have h := (((hasSum_nat_add_iff' (u + 1)).mpr hs.hasSum).sub
    ((hasSum_nat_add_iff' (v + 1)).mpr hs.hasSum)).mul_left
      ((1 : ℝ) / ((v - u : ℕ) : ℝ))
  convert h using 1
  · ext n
    have hg : ((v - u : ℕ) : ℝ) = (v : ℝ) - u := Nat.cast_sub huv.le
    have hg0 : (v : ℝ) - u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast huv.ne')
    rw [hg]
    push_cast
    field_simp
    ring
  · rw [hf]
    ring

private theorem series_value (r s : ℕ) :
    HasSum (fun n : ℕ =>
      1 / ((r + n + 1 : ℝ) ^ 2 * (s + n + 1 : ℝ)) +
        1 / ((r + n + 1 : ℝ) * (s + n + 1 : ℝ) ^ 2))
      (if r = s then
        2 * ((riemannZeta (3 : ℂ)).re - ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 3)
      else
        (1 : ℝ) / ((max r s - min r s : ℕ) : ℝ) *
          ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1 : ℝ) / (m : ℝ) ^ 2) := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · simpa only [ite_eq_right hrs.ne, max_eq_right hrs.le, min_eq_left hrs.le] using
      off_diagonal_series r s hrs
  · simpa using diagonal_series r
  · have h := off_diagonal_series s r hsr
    rw [ite_eq_right hsr.ne', max_eq_left hsr.le, min_eq_right hsr.le]
    convert h using 1
    ext n
    ring

private theorem reciprocal_den_dvd (m N : ℕ) (hm : 0 < m) (hN : m ≤ N) :
    ((1 : ℚ) / (m : ℚ) ^ 2).den ∣ (Nat.lcmUpto N) ^ 2 := by
  rw [one_div, ← inv_pow, Rat.den_pow, Rat.inv_natCast_den_of_pos hm]
  exact pow_dvd_pow_of_dvd (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hm, hN⟩)) 2

private theorem rational_value (u v : ℕ) (h : u < v) :
    0 < (1 : ℚ) / (v - u : ℕ) *
        ∑ m ∈ Finset.Icc (u + 1) v, (1 : ℚ) / (m : ℚ) ^ 2 ∧
    ((1 : ℚ) / (v - u : ℕ) *
        ∑ m ∈ Finset.Icc (u + 1) v, (1 : ℚ) / (m : ℚ) ^ 2).den ∣
      (Nat.lcmUpto v) ^ 3 := by
  have hgap : 0 < v - u := Nat.sub_pos_of_lt h
  have hsum : 0 < ∑ m ∈ Finset.Icc (u + 1) v, (1 : ℚ) / (m : ℚ) ^ 2 := by
    apply Finset.sum_pos
    · intro m hm
      have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      positivity
    · exact ⟨v, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
  refine ⟨mul_pos (by positivity) hsum, ?_⟩
  have hden : (∑ m ∈ Finset.Icc (u + 1) v, (1 : ℚ) / (m : ℚ) ^ 2).den ∣
      (Nat.lcmUpto v) ^ 2 := by
    apply (Finset.Rat.den_sum_dvd_lcm_den _ _).trans
    apply Finset.lcm_dvd
    intro m hm
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    exact reciprocal_den_dvd m v hm0 (Finset.mem_Icc.mp hm).2
  have hgapden : ((1 : ℚ) / (v - u : ℕ)).den ∣ Nat.lcmUpto v := by
    rw [one_div, Rat.inv_natCast_den_of_pos hgap]
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hgap, Nat.sub_le _ _⟩)
  simpa [pow_succ, mul_comm] using
    (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul hgapden hden)

/-- **Beukers's logarithmic double integral and its denominator.** For integers $r, s \ge 0$,
the improper integral of $(-\log(xy)) x^r y^s / (1 - xy)$ over $(0, 1)^2$ converges, and
$$\int_0^1 \int_0^1 \frac{-\log(xy)}{1 - xy}\, x^r y^s\, dx\, dy =
\begin{cases}
2\left(\zeta(3) - \sum_{m=1}^{r} \dfrac{1}{m^3}\right) & \text{if } r = s, \\
\dfrac{1}{|r - s|} \sum_{m = \min(r, s) + 1}^{\max(r, s)} \dfrac{1}{m^2} & \text{if } r \ne s.
\end{cases}$$
In particular, when $r \ne s$ the integral is a positive rational number whose denominator (in
lowest terms) divides $d_{\max(r,s)}^3$, where $d_N = \mathrm{lcm}\{1, \dots, N\}$ (with
$d_0 = 1$). At $r = s = 0$ the empty sum vanishes and the integral equals $2\zeta(3)$.

Here $\zeta(3)$ is `(riemannZeta 3).re`, and $d_N$ is `Nat.lcmUpto N`.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*, Bulletin of
the London Mathematical Society 11 (1979), no. 3, pp. 268–272, Lemma 2,
https://doi.org/10.1112/blms/11.3.268. -/
public theorem beukersLogDoubleIntegral_eq_and_denominator (r s : ℕ) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => beukersLogIntegrand r s p.1 p.2)
      (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1) ∧
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, beukersLogIntegrand r s x y) =
      (if r = s then
        2 * ((riemannZeta (3:ℂ)).re - ∑ m ∈ Finset.Icc 1 r, (1:ℝ)/(m:ℝ)^3)
      else
        (1:ℝ)/((max r s - min r s : ℕ):ℝ) *
          ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1:ℝ)/(m:ℝ)^2) ∧
    (r ≠ s →
      ∃ q : ℚ, 0 < q ∧ (q:ℝ) =
        (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, beukersLogIntegrand r s x y) ∧
        q.den ∣ (Nat.lcmUpto (max r s))^3)
    := by
  have heq :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, beukersLogIntegrand r s x y) =
        (if r = s then
          2 * ((riemannZeta (3 : ℂ)).re - ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 3)
        else
          (1 : ℝ) / ((max r s - min r s : ℕ) : ℝ) *
            ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1 : ℝ) / (m : ℝ) ^ 2) := by
    have h := hasSum_integrals r s
    simp_rw [integral_term, Nat.cast_add] at h
    have hi :
        (∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
          beukersLogIntegrand r s p.1 p.2) =
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, beukersLogIntegrand r s x y) := by
      rw [MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.setIntegral_prod _ (by
          simpa only [MeasureTheory.Measure.volume_eq_prod] using integrand_integrable r s)]
      simp_rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hi.symm.trans (h.unique (series_value r s))
  refine ⟨integrand_integrable r s, heq, ?_⟩
  intro h
  have hlt : min r s < max r s := by omega
  let q : ℚ := (1 : ℚ) / (max r s - min r s : ℕ) *
    ∑ m ∈ Finset.Icc (min r s + 1) (max r s), (1 : ℚ) / (m : ℚ) ^ 2
  have hq := rational_value (min r s) (max r s) hlt
  refine ⟨q, hq.1, ?_, hq.2⟩
  rw [heq, ite_eq_right h]
  dsimp only [q]
  push_cast
  rfl

end MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted
