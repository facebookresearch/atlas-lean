/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! # Where anonymous-reserve revenue increases

The expected revenue `anonymousReserveRevenue μ r` of the second-price auction with anonymous
reserve `r` is nondecreasing on any interval `[r, s]` on which every buyer's CDF is a
differentiable function `G i` whose posted-price revenue `t (1 - G i t)` is nondecreasing, that is
`t · G i' t ≤ 1 - G i t` (a nonpositive virtual value). The CDF must equal `G i` inside the
interval, and its left limit must equal `G i` at both ends: an atom at the right end `s` is
allowed, since a reserve equal to a buyer's value sells, but one at the left end `r` is not.

The proof compares, for `r ≤ s`, the identity
`AR(s) - AR(r) = s P(highest ≥ s) - r P(highest ≥ r) - ∫_r^s P(second > t) dt`
(`anonymousReserveRevenue_eq`) with the derivative of `h(t) = t (1 - ∏ G i t)`: pointwise
`h'(t) - P(second > t) = ∑ i (1 - G i t - t G i' t) ∏_{j ≠ i} G j t ≥ 0`.
This is the monotonicity step in the proof of Lemma 9 of Y. Jin, P. Lu, Z. G. Tang and T. Xiao,
"Tight revenue gaps among simple mechanisms", *SIAM Journal on Computing*,
doi:10.1137/19M126178X (Appendix E of the author version arXiv:1804.00480v2), where the
condition is that the virtual value `t - (1 - G)/G'` is nonpositive.

* `anonymousReserveRevenue_le_of_revenue_monotone`: `AR(r) ≤ AR(s)` under the hypotheses above.
-/

open MeasureTheory Finset Set
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {n : ℕ}

/-- With all buyers' CDF values `G i` in `[0, 1]` and nondecreasing posted-price revenues, the
probability that the second-highest value exceeds `t` is at most the derivative of
`t (1 - ∏ G i)`. -/
theorem one_sub_secondCDF_le (G g : Fin n → ℝ) (t : ℝ) (hG : ∀ i, 0 ≤ G i)
    (hvv : ∀ i, t * g i ≤ 1 - G i) :
    1 - ((∏ i, G i) + ∑ i, (1 - G i) * ∏ j ∈ univ.erase i, G j) ≤
      (1 - ∏ i, G i) - t * ∑ i, (∏ j ∈ univ.erase i, G j) * g i := by
  have h : 0 ≤ ∑ i, (1 - G i - t * g i) * ∏ j ∈ univ.erase i, G j :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (by linarith [hvv i]) (Finset.prod_nonneg fun j _ => hG j)
  have e : ∑ i, (1 - G i - t * g i) * ∏ j ∈ univ.erase i, G j =
      ∑ i, (1 - G i) * ∏ j ∈ univ.erase i, G j - t * ∑ i, (∏ j ∈ univ.erase i, G j) * g i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

variable (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma toReal_measure_Iio_le_one [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) (x : ℝ) :
    (μ i (Iio x)).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ i) (s := Iio x))

/-- The posted-price part of the revenue in terms of strict lower tails. -/
lemma ofReal_mul_pi_le_highestBid {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x * Measure.pi μ {b | x ≤ highestBid b} =
      ENNReal.ofReal (x * (1 - ∏ i, (μ i (Iio x)).toReal)) := by
  rcases hx.lt_or_eq with hx | rfl
  · have hQ : ∏ i, μ i (Iio x) ≤ 1 := Finset.prod_le_one fun i _ => prob_le_one
    rw [pi_le_highestBid μ hx, ENNReal.ofReal_mul hx.le]
    congr 1
    rw [ENNReal.ofReal_sub _ (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_one, ← ENNReal.toReal_prod,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hQ)]
  · simp

/-- The probability that the second-highest value exceeds `t ≥ 0`, as a real number. -/
lemma toReal_pi_lt_secondHighestBid {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ {b | t < secondHighestBid b}).toReal =
      1 - ((∏ i, (μ i (Iic t)).toReal) +
        ∑ i, (1 - (μ i (Iic t)).toReal) * ∏ j ∈ univ.erase i, (μ j (Iic t)).toReal) := by
  classical
  have hIoi : ∀ i, (μ i (Ioi t)).toReal = 1 - (μ i (Iic t)).toReal := fun i => by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hset : {b : Fin n → ℝ | t < secondHighestBid b} = {b | secondHighestBid b ≤ t}ᶜ := by
    ext b; simp
  rw [hset, prob_compl_eq_one_sub (measurableSet_le measurable_secondHighestBid measurable_const),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    pi_secondHighestBid_le μ ht, ENNReal.toReal_add, ENNReal.toReal_prod, ENNReal.toReal_sum]
  · congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, hIoi]
  · exact fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)
  · exact ENNReal.prod_ne_top fun j _ => measure_ne_top _ _
  · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)

variable [Nonempty (Fin n)]

/-- **Anonymous-reserve revenue is nondecreasing where every buyer's price revenue is.**
If on `[r, s]`, `0 ≤ r ≤ s`, every buyer's CDF agrees with a function `G i` that is continuous on
`[r, s]`, differentiable inside with `t · G i' t ≤ 1 - G i t`, and whose strict lower tail at both
ends is `G i`, then the reserve `s` earns at least as much as the reserve `r`. -/
theorem anonymousReserveRevenue_le_of_revenue_monotone {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (G g : Fin n → ℝ → ℝ) (hcont : ∀ i, ContinuousOn (G i) (Icc r s))
    (hderiv : ∀ i, ∀ x ∈ Ioo r s, HasDerivAt (G i) (g i x) x)
    (hvv : ∀ i, ∀ x ∈ Ioo r s, x * g i x ≤ 1 - G i x)
    (hIic : ∀ i, ∀ x ∈ Ioo r s, (μ i (Iic x)).toReal = G i x)
    (hIio_r : ∀ i, (μ i (Iio r)).toReal = G i r) (hIio_s : ∀ i, (μ i (Iio s)).toReal = G i s) :
    anonymousReserveRevenue μ r ≤ anonymousReserveRevenue μ s := by
  classical
  have hs : 0 ≤ s := hr.trans hrs
  set T : ℝ → ℝ≥0∞ := fun t => Measure.pi μ {b | t < secondHighestBid b} with hT
  set φ : ℝ → ℝ := fun t => (T t).toReal with hφ
  set h : ℝ → ℝ := fun t => t * (1 - ∏ i, G i t) with hh
  set h' : ℝ → ℝ := fun t =>
    (1 - ∏ i, G i t) - t * ∑ i, (∏ j ∈ univ.erase i, G j t) * g i t with hh'
  have hTfin : ∀ t, T t ≠ ⊤ := fun t => measure_ne_top _ _
  have hφ_anti : AntitoneOn φ (Icc r s) := fun x _ y _ hxy =>
    ENNReal.toReal_mono (hTfin x) (measure_mono fun b (hb : y < secondHighestBid b) =>
      lt_of_le_of_lt hxy hb)
  have hφ_int : IntegrableOn φ (Icc r s) := hφ_anti.integrableOn_isCompact isCompact_Icc
  -- the integral over `(r, s]`
  have hlint : ∫⁻ t in Ioc r s, T t = ENNReal.ofReal (∫ t in r..s, φ t) := by
    rw [intervalIntegral.integral_of_le hrs, ofReal_integral_eq_lintegral_ofReal
      (hφ_int.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun t => ENNReal.toReal_nonneg)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    exact (ENNReal.ofReal_toReal (hTfin t)).symm
  -- the fundamental-theorem bound
  have hcont_h : ContinuousOn h (Icc r s) :=
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_finsetProd _ fun i _ => hcont i))
  have hderiv_h : ∀ x ∈ Ioo r s, HasDerivWithinAt h (h' x) (Ioi x) x := by
    intro x hx
    have hp : HasDerivAt (fun t => ∏ i, G i t) (∑ i, (∏ j ∈ univ.erase i, G j x) • g i x) x :=
      HasDerivAt.fun_finsetProd fun i _ => hderiv i x hx
    have := (hasDerivAt_id' x).mul (hp.const_sub 1)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [smul_eq_mul, hh']
    ring
  have hle : ∀ x ∈ Ioo r s, φ x ≤ h' x := by
    intro x hx
    have hx0 : 0 ≤ x := hr.trans hx.1.le
    simp only [hφ, hT, hh']
    rw [toReal_pi_lt_secondHighestBid μ hx0]
    simp_rw [hIic _ x hx]
    refine one_sub_secondCDF_le (fun i => G i x) (fun i => g i x) x (fun i => ?_)
      (fun i => hvv i x hx)
    rw [← hIic i x hx]; exact ENNReal.toReal_nonneg
  have hFTC := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hrs hcont_h hderiv_h
    hφ_int hle
  -- assemble
  have hhr : ENNReal.ofReal r * Measure.pi μ {b | r ≤ highestBid b} = ENNReal.ofReal (h r) := by
    rw [ofReal_mul_pi_le_highestBid μ hr]; simp_rw [hIio_r, hh]
  have hhs : ENNReal.ofReal s * Measure.pi μ {b | s ≤ highestBid b} = ENNReal.ofReal (h s) := by
    rw [ofReal_mul_pi_le_highestBid μ hs]; simp_rw [hIio_s, hh]
  have hhr0 : 0 ≤ h r := by
    simp only [hh]; rw [← Finset.prod_congr rfl fun i _ => hIio_r i]
    exact mul_nonneg hr (sub_nonneg.2 (Finset.prod_le_one₀ (fun i _ => ENNReal.toReal_nonneg)
      fun i _ => toReal_measure_Iio_le_one μ i r))
  have hint0 : 0 ≤ ∫ t in r..s, φ t :=
    intervalIntegral.integral_nonneg hrs fun t _ => ENNReal.toReal_nonneg
  rw [anonymousReserveRevenue_eq μ hr, anonymousReserveRevenue_eq μ hs, hhr, hhs,
    ← Ioc_union_Ioi_eq_Ioi hrs, lintegral_union measurableSet_Ioi
      (Set.disjoint_left.2 fun t (h1 : t ∈ Ioc r s) (h2 : t ∈ Ioi s) =>
        absurd h1.2 (not_le.2 h2)), hlint, ← add_assoc,
    ← ENNReal.ofReal_add hhr0 hint0]
  exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
