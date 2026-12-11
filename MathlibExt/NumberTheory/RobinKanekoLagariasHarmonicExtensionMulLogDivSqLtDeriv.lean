/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.NumberTheory.HarmonicExtensionNatCast
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn
import MathlibExt.NumberTheory.HarmonicExtensionLogBound

/-!
# Lower bound for the derivative of the harmonic extension

For real `x ≥ 4`, the derivative of the real extension `H` of the harmonic numbers
satisfies `H(x) * log H(x) / x ^ 2 < H'(x)`.

The derivative is computed by differentiating under the integral sign, which gives
`H'(x) = ∫ t in 0..1, t ^ x * log t / (t - 1)`. This integral is at least `1 / (x + 1)`
because the integrand dominates `t ^ x` pointwise on `(0, 1)`, and
`∫ t in 0..1, t ^ x` equals `1 / (x + 1)`. The upper bound
`H(x) * log H(x) / x ^ 2 < 1 / (x + 1)` follows from the logarithmic upper bound for `H(x)`
together with elementary estimates for `log H(x)` and `(log x) ^ 2`.

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
  Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, pp. 1–15,
  Lemma 10. <https://math.colgate.edu/~integers/aa86/aa86.pdf>
-/

namespace MetaMathlibExt

open Filter MeasureTheory Real Set Topology

-- Key estimate: -t * log t ≤ 1 - t for t > 0 (from Real.one_sub_inv_le_log_of_pos).
private lemma neg_t_mul_log_le (t : ℝ) (h0 : 0 < t) : -t * Real.log t ≤ 1 - t := by
  have h := Real.one_sub_inv_le_log_of_pos h0
  have h2 := mul_le_mul_of_nonneg_right h (le_of_lt h0)
  rw [sub_mul, inv_mul_cancel₀ (ne_of_gt h0), one_mul, mul_comm (Real.log t) t] at h2
  linarith

-- Pointwise bound: |log t| / (1 - t) ≤ |log t| + 1 on (0, 1).
private lemma neg_log_div_le (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    -Real.log t / (1 - t) ≤ -Real.log t + 1 := by
  have hlog : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt h0) (le_of_lt h1)
  have h1t : (0 : ℝ) < 1 - t := sub_pos.mpr h1
  have hkey := neg_t_mul_log_le t h0
  rw [div_le_iff₀ h1t]
  nlinarith [hlog, hkey, h0, h1, mul_nonneg (le_of_lt h0) (neg_nonneg.mpr hlog)]

-- Pointwise bound: t^3 * |log t| ≤ t^2 on (0, 1).
private lemma rpow_three_mul_neg_log_le (t : ℝ) (h0 : 0 < t) (_h1 : t < 1) :
    t ^ (3 : ℝ) * (-Real.log t) ≤ t ^ (2 : ℝ) := by
  have h2 : (0 : ℝ) ≤ t ^ (2 : ℝ) := Real.rpow_nonneg (le_of_lt h0) 2
  have h3 : t * (-Real.log t) ≤ 1 := by
    have hkey := neg_t_mul_log_le t h0
    linarith
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add (by positivity : (0 : ℝ) < t),
    Real.rpow_one]
  calc t ^ (2 : ℝ) * t * -Real.log t = t ^ (2 : ℝ) * (t * -Real.log t) := by ring
    _ ≤ t ^ (2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 h2
    _ = t ^ (2 : ℝ) := mul_one _

-- Full domination on (0, 1): for y ≥ 3, |t^y * log t / (t - 1)| ≤ t^2 + t^3.
private lemma deriv_integrand_norm_le (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (y : ℝ) (hy : 3 ≤ y) :
    ‖t ^ y * Real.log t / (t - 1)‖ ≤ t ^ (2 : ℝ) + t ^ (3 : ℝ) := by
  have hlog : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt h0) (le_of_lt h1)
  have ht1 : t - 1 < 0 := sub_neg.mpr h1
  have h1t : (0 : ℝ) < 1 - t := sub_pos.mpr h1
  have hnn : (0 : ℝ) ≤ t ^ y := Real.rpow_nonneg (le_of_lt h0) y
  have hval_nn : (0 : ℝ) ≤ t ^ y * Real.log t / (t - 1) :=
    div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hnn hlog) (le_of_lt ht1)
  rw [Real.norm_eq_abs, abs_of_nonneg hval_nn]
  have hsplit : Real.log t / (t - 1) = -Real.log t / (1 - t) := by
    have h : (1 : ℝ) - t = -(t - 1) := by ring
    rw [h, neg_div_neg_eq]
  have hle1 : t ^ y ≤ t ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1.le hy
  have hle2 : -Real.log t / (1 - t) ≤ -Real.log t + 1 := neg_log_div_le t h0 h1
  have hpos : (0 : ℝ) ≤ -Real.log t / (1 - t) :=
    div_nonneg (neg_nonneg.mpr hlog) (le_of_lt h1t)
  have h3nn : (0 : ℝ) ≤ t ^ (3 : ℝ) := Real.rpow_nonneg (le_of_lt h0) 3
  calc t ^ y * Real.log t / (t - 1) = t ^ y * (Real.log t / (t - 1)) := by ring
    _ = t ^ y * (-Real.log t / (1 - t)) := by rw [hsplit]
    _ ≤ t ^ (3 : ℝ) * (-Real.log t / (1 - t)) := mul_le_mul_of_nonneg_right hle1 hpos
    _ ≤ t ^ (3 : ℝ) * (-Real.log t + 1) := mul_le_mul_of_nonneg_left hle2 h3nn
    _ = t ^ (3 : ℝ) * -Real.log t + t ^ (3 : ℝ) := by ring
    _ ≤ t ^ (2 : ℝ) + t ^ (3 : ℝ) := by linarith [rpow_three_mul_neg_log_le t h0 h1]

-- Measurability of the integrand in t.
private lemma measurable_harmonic_integrand (y : ℝ) (hy : 0 < y) :
    Measurable fun t : ℝ => (t ^ y - 1) / (t - 1) :=
  ((Real.continuous_rpow_const hy.le).measurable.sub_const 1).div
    (continuous_id.sub continuous_const).measurable

-- Measurability of the differentiated integrand in t.
private lemma measurable_deriv_integrand (y : ℝ) (hy : 0 < y) :
    Measurable fun t : ℝ => t ^ y * Real.log t / (t - 1) := by
  have hlog : Measurable fun t : ℝ => Real.log t := measurable_id.log
  exact (((Real.continuous_rpow_const hy.le).measurable.mul hlog).div
    (continuous_id.sub continuous_const).measurable)

-- Differentiability of the harmonic extension with explicit derivative integral.
private lemma harmonicExtension_hasDerivAt (x : ℝ) (hx : 4 ≤ x) :
    HasDerivAt harmonicExtension (∫ t in (0 : ℝ)..1, t ^ x * Real.log t / (t - 1)) x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hs : Ioo (x - 1) (x + 1) ∈ 𝓝 x :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : ∀ y ∈ Ioo (x - 1) (x + 1), (3 : ℝ) ≤ y ∧ (0 : ℝ) < y := by
    intro y hy
    constructor <;> linarith [hy.1, hx]
  have hF_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable
        (fun t => (Ioc (0 : ℝ) 1).indicator (fun t => (t ^ y - 1) / (t - 1)) t)
        volume := by
    filter_upwards [hs] with y hy
    exact ((measurable_harmonic_integrand y (hmem y hy).2).indicator
      measurableSet_Ioc).aestronglyMeasurable
  have hF_int : Integrable
      (fun t => (Ioc (0 : ℝ) 1).indicator (fun t => (t ^ x - 1) / (t - 1)) t)
      volume := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    set n : ℕ := ⌈x⌉₊
    have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
    have hgeom (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        (t ^ (n : ℝ) - 1) / (t - 1) = ∑ k ∈ Finset.range n, t ^ k := by
      rw [Real.rpow_natCast]
      exact (geom_sum_eq (ne_of_lt ht.2) n).symm
    have hbound : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range n, t ^ k)
        volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ fun k _ ↦ continuous_id.pow k
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbound ⊢
    refine hbound.mono' ?_ ?_
    · exact (measurable_harmonic_integrand x hx0).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have hinv : (t - 1)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr ht.2.le)
      have hpow : t ^ x ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (show (0 : ℝ) ≤ x by linarith)
      have h0 : (0 : ℝ) ≤ (t ^ x - 1) / (t - 1) :=
        div_nonneg_of_nonpos (sub_nonpos.mpr hpow) (sub_nonpos.mpr ht.2.le)
      have hle : (t ^ x - 1) / (t - 1) ≤ ∑ k ∈ Finset.range n, t ^ k := by
        rw [← hgeom t ht]
        simpa only [div_eq_mul_inv] using
          mul_le_mul_of_nonpos_right
            (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hxn) 1)
            hinv
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle
  have hF'_meas : AEStronglyMeasurable
      (fun t => (Ioc (0 : ℝ) 1).indicator (fun t => t ^ x * Real.log t / (t - 1)) t)
      volume :=
    ((measurable_deriv_integrand x hx0).indicator measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, ∀ y ∈ Ioo (x - 1) (x + 1),
      ‖(Ioc (0 : ℝ) 1).indicator (fun t => t ^ y * Real.log t / (t - 1)) t‖ ≤
        (Ioc (0 : ℝ) 1).indicator (fun t => t ^ (2 : ℝ) + t ^ (3 : ℝ)) t := by
    refine Filter.Eventually.of_forall fun t y hy => ?_
    by_cases htIoc : t ∈ Ioc (0 : ℝ) 1
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [Set.indicator_of_mem htIoc, Real.one_rpow, Real.log_one, mul_zero,
          zero_div, norm_zero]
        positivity
      · have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 ht1⟩
        simp only [Set.indicator_of_mem htIoc]
        exact deriv_integrand_norm_le t htIoo.1 htIoo.2 y (hmem y hy).1
    · simp only [Set.indicator_of_notMem htIoc]
      exact norm_zero.le
  have h_bound_int : Integrable
      (fun t => (Ioc (0 : ℝ) 1).indicator (fun t => t ^ (2 : ℝ) + t ^ (3 : ℝ)) t)
      volume := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).add
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h_deriv : ∀ᵐ t ∂volume, ∀ y ∈ Ioo (x - 1) (x + 1),
      HasDerivAt (fun y => (Ioc (0 : ℝ) 1).indicator (fun t => (t ^ y - 1) / (t - 1)) t)
        ((Ioc (0 : ℝ) 1).indicator (fun t => t ^ y * Real.log t / (t - 1)) t) y := by
    refine Filter.Eventually.of_forall fun t y _hy => ?_
    by_cases htIoc : t ∈ Ioc (0 : ℝ) 1
    · have ht0 : (0 : ℝ) < t := htIoc.1
      have hbase : HasDerivAt (fun y : ℝ => t ^ y) (Real.log t * 1 * t ^ y) y :=
        HasDerivAt.const_rpow ht0 (hasDerivAt_id' y)
      have hsub := HasDerivAt.sub_const (1 : ℝ) hbase
      have hdiv := hsub.div_const (t - 1)
      have hval : (Real.log t * 1 * t ^ y) / (t - 1) = t ^ y * Real.log t / (t - 1) := by
        ring
      simp only [Set.indicator_of_mem htIoc]
      rw [← hval]
      exact hdiv
    · simp only [Set.indicator_of_notMem htIoc]
      exact hasDerivAt_const y 0
  obtain ⟨-, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun y t => (Ioc (0 : ℝ) 1).indicator (fun t => (t ^ y - 1) / (t - 1)) t)
    (F' := fun y t => (Ioc (0 : ℝ) 1).indicator (fun t => t ^ y * Real.log t / (t - 1)) t)
    (bound := fun t => (Ioc (0 : ℝ) 1).indicator (fun t => t ^ (2 : ℝ) + t ^ (3 : ℝ)) t)
    (s := Ioo (x - 1) (x + 1)) (x₀ := x)
    hs hF_meas hF_int hF'_meas h_bound h_bound_int h_deriv
  have hder2 : HasDerivAt
      (fun y => ∫ t, (Ioc (0 : ℝ) 1).indicator (fun t => (t ^ y - 1) / (t - 1)) t ∂volume)
      (∫ t, (Ioc (0 : ℝ) 1).indicator (fun t => t ^ x * Real.log t / (t - 1)) t ∂volume)
      x := hder
  have hFun : (fun y => ∫ t, (Ioc (0 : ℝ) 1).indicator (fun t => (t ^ y - 1) / (t - 1)) t
      ∂volume) = harmonicExtension := by
    funext y
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hVal : (∫ t, (Ioc (0 : ℝ) 1).indicator (fun t => t ^ x * Real.log t / (t - 1)) t
      ∂volume) = ∫ t in (0 : ℝ)..1, t ^ x * Real.log t / (t - 1) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hFun, hVal] at hder2
  exact hder2

-- Lower bound for the derivative: 1/(x+1) ≤ H'(x) for x ≥ 4.
private lemma harmonicExtension_deriv_ge (x : ℝ) (hx : 4 ≤ x) :
    1 / (x + 1) ≤ deriv harmonicExtension x := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [(harmonicExtension_hasDerivAt x hx).deriv]
  have hlower : IntervalIntegrable (fun t : ℝ => t ^ x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hupper : IntervalIntegrable (fun t : ℝ => t ^ x * Real.log t / (t - 1)) volume 0 1 := by
    have hbound : IntervalIntegrable (fun t : ℝ => t ^ (2 : ℝ) + t ^ (3 : ℝ)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbound ⊢
    refine hbound.mono' ?_ ?_
    · exact (measurable_deriv_integrand x hx0).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact deriv_integrand_norm_le t ht.1 ht.2 x (by linarith)
  have hle : (∫ t in (0 : ℝ)..1, t ^ x) ≤ ∫ t in (0 : ℝ)..1, t ^ x * Real.log t / (t - 1) :=
    intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hlower hupper fun t ht => by
      have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht.1
      have ht1 : t - 1 < 0 := sub_neg.mpr ht.2
      have hnn : (0 : ℝ) ≤ t ^ x := Real.rpow_nonneg (le_of_lt ht.1) x
      have h1 : (1 : ℝ) ≤ Real.log t / (t - 1) := by
        have hnonneg : (0 : ℝ) ≤ (Real.log t - (t - 1)) / (t - 1) :=
          div_nonneg_of_nonpos (sub_nonpos.mpr hlog) (le_of_lt ht1)
        have heq : (Real.log t - (t - 1)) / (t - 1) = Real.log t / (t - 1) - 1 := by
          rw [sub_div, div_self (ne_of_lt ht1)]
        rw [heq] at hnonneg
        linarith
      calc t ^ x = t ^ x * 1 := (mul_one _).symm
        _ ≤ t ^ x * (Real.log t / (t - 1)) := mul_le_mul_of_nonneg_left h1 hnn
        _ = t ^ x * Real.log t / (t - 1) := by ring
  have hval : (∫ t in (0 : ℝ)..1, t ^ x) = 1 / (x + 1) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < x)),
      Real.one_rpow, Real.zero_rpow (by linarith : x + 1 ≠ 0), sub_zero]
  rw [← hval]
  exact hle

-- Upper bound: H(x) * log H(x) / x^2 < 1/(x+1) for x ≥ 4,
-- from the Lemma 7 bound on H(x) and elementary log estimates.
private lemma harmonicExtension_mul_log_div_sq_lt_one_div (x : ℝ) (hx : 4 ≤ x) :
    harmonicExtension x * Real.log (harmonicExtension x) / x ^ 2 < 1 / (x + 1) := by
  let c : ℝ := 6 / π ^ 2
  let d : ℝ := 1 + c / x
  let t : ℝ := log x
  have hx0 : 0 < x := by positivity
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hx2 : (0 : ℝ) < x ^ 2 := by positivity
  have ht : 0 < t := log_pos (by linarith)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hd₁ : 1 ≤ d := le_add_of_nonneg_right (div_nonneg hc.le hx0.le)
  have hbound : harmonicExtension x < 2 * t / d := by
    simpa only [t, d, c, div_div] using harmonicExtension_lt_two_log x hx
  by_cases hpos : 0 < harmonicExtension x
  · have he : (8 / 3 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have hlogc : log (8 / 3 : ℝ) ≤ 1 :=
      (log_le_iff_le_exp (by norm_num)).2 he.le
    have htangent : log (2 * t) ≤ (3 / 4) * t := by
      have hu : 0 < (3 / 4 : ℝ) * t := by positivity
      have h := log_le_sub_one_of_pos hu
      rw [show 2 * t = (3 / 4 * t) * (8 / 3) by ring, log_mul hu.ne' (by norm_num)]
      linarith
    have hlogH : log (harmonicExtension x) ≤ (3 / 4) * t := by
      apply (log_le_log hpos ?_).trans htangent
      exact hbound.le.trans (by
        simpa only [div_one] using div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * t)
          zero_lt_one hd₁)
    have hs : 0 < sqrt x := sqrt_pos.2 hx0
    have hslog : log (sqrt x) ≤ (3 / 8) * sqrt x := by
      have he₀ : 0 < exp 1 := exp_pos _
      have h := log_le_sub_one_of_pos (div_pos hs he₀)
      rw [log_div hs.ne' he₀.ne', log_exp] at h
      refine (show log (sqrt x) ≤ sqrt x / exp 1 by linarith).trans ?_
      apply (div_le_iff₀ he₀).2
      have hprod := mul_nonneg hs.le (sub_nonneg.mpr he.le)
      linarith [hprod]
    have ht_s : t ≤ (3 / 4) * sqrt x := by
      have heq : t = 2 * log (sqrt x) := by
        have h := log_pow (sqrt x) 2
        rw [sq_sqrt hx0.le] at h
        simpa only [t, Nat.cast_ofNat] using h
      linarith
    have hsq : t ^ 2 ≤ (9 / 16) * x := calc
      _ ≤ ((3 / 4) * sqrt x) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, sq_sqrt hx0.le]; norm_num
    have hmain : harmonicExtension x * Real.log (harmonicExtension x) < 3 * t ^ 2 / (2 * d) := by
      calc harmonicExtension x * Real.log (harmonicExtension x)
          ≤ harmonicExtension x * ((3 / 4) * t) :=
            mul_le_mul_of_nonneg_left hlogH hpos.le
        _ < (2 * t / d) * ((3 / 4) * t) := mul_lt_mul_of_pos_right hbound (by positivity)
        _ = 3 * t ^ 2 / (2 * d) := by ring
    have hfin : 3 * t ^ 2 / (2 * d) ≤ x ^ 2 / (x + 1) := by
      have hd2 : (0 : ℝ) < 2 * d := by positivity
      rw [div_le_iff₀ hd2]
      have hmul2 : x ^ 2 / (x + 1) * (2 * d) = x ^ 2 * (2 * d) / (x + 1) := by ring
      rw [hmul2, le_div_iff₀ hx1]
      have hsq3 : 3 * t ^ 2 * (x + 1) ≤ 27 * x * (x + 1) / 16 := by
        have h3x1 : (0 : ℝ) ≤ 3 * (x + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hsq h3x1
        linarith [hmul]
      have hdx : d * x = x + c := by
        have hxn : x ≠ 0 := ne_of_gt hx0
        dsimp only [d]
        rw [add_mul, div_mul_cancel₀ _ hxn, one_mul]
      have hpi2 : π ^ 2 < 16 := by
        calc π ^ 2 = π * π := by ring
          _ < 4 * π := mul_lt_mul_of_pos_right Real.pi_lt_four Real.pi_pos
          _ < 4 * 4 := mul_lt_mul_of_pos_left Real.pi_lt_four (by norm_num)
          _ = 16 := by norm_num
      have hc7 : (7 : ℝ) / 32 ≤ c := by
        have hpi2' : (0 : ℝ) < π ^ 2 := by positivity
        dsimp only [c]
        rw [le_div_iff₀ hpi2']
        linarith [hpi2]
      have hlin : (0 : ℝ) ≤ 5 * x + 32 * c - 27 := by linarith [hx, hc7]
      have hprod := mul_nonneg hx0.le hlin
      have hkey : 27 * x * (x + 1) / 16 ≤ x ^ 2 * (2 * d) := by
        have heq : x ^ 2 * (2 * d) = 2 * x * (x + c) := by
          have h2 : x ^ 2 * (2 * d) = 2 * x * (d * x) := by ring
          rw [h2, hdx]
        rw [heq]
        have hkey' : 27 * x * (x + 1) ≤ 16 * (2 * x * (x + c)) := by linarith [hprod]
        linarith [hkey']
      linarith [hsq3, hkey]
    have hHH : harmonicExtension x * Real.log (harmonicExtension x) < x ^ 2 / (x + 1) :=
      lt_of_lt_of_le hmain hfin
    rw [div_lt_iff₀ hx2]
    have heq : (1 : ℝ) / (x + 1) * x ^ 2 = x ^ 2 / (x + 1) := by ring
    rw [heq]
    exact hHH
  · have hprod : harmonicExtension x * Real.log (harmonicExtension x) ≤ 1 := by
      rcases (le_of_not_gt hpos).eq_or_lt with hz | hn
      · rw [hz, zero_mul]
        norm_num
      · have hlow : (harmonicExtension x)⁻¹ ≤ Real.log (harmonicExtension x) := by
          simpa only [inv_neg, neg_neg, Real.log_neg_eq_log] using
            neg_inv_le_log (neg_nonneg.mpr hn.le)
        exact (mul_le_mul_of_nonpos_left hlow hn.le).trans_eq (mul_inv_cancel₀ hn.ne)
    have h12 : (1 : ℝ) / x ^ 2 < 1 / (x + 1) := by
      rw [div_lt_iff₀ hx2]
      have heq : (1 : ℝ) / (x + 1) * x ^ 2 = x ^ 2 / (x + 1) := by ring
      rw [heq, lt_div_iff₀ hx1]
      have h4 : (0 : ℝ) ≤ (x - 4) * (x + 3) := mul_nonneg (sub_nonneg.mpr hx) (by linarith)
      linarith [h4]
    calc harmonicExtension x * Real.log (harmonicExtension x) / x ^ 2 ≤ 1 / x ^ 2 :=
          div_le_div_of_nonneg_right hprod hx2.le
      _ < 1 / (x + 1) := h12

/-- **Lower bound for the derivative $H'(x)$.** With $H$ the real extension of the harmonic numbers
and $\log$ the natural logarithm, every real $x \ge 4$ satisfies
$$H'(x) > \frac{H(x) \log H(x)}{x^2}.$$

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 10 (`integers-2026-A86-lem-10`).
-/
public theorem harmonicExtension_mul_log_div_sq_lt_deriv (x : ℝ) (hx : 4 ≤ x) :
    harmonicExtension x * log (harmonicExtension x) / x ^ 2 < deriv harmonicExtension x := by
  exact lt_of_lt_of_le (harmonicExtension_mul_log_div_sq_lt_one_div x hx)
    (harmonicExtension_deriv_ge x hx)

end MetaMathlibExt
