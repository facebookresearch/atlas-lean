/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # The reserves `v₂` and `v₃` in Jin et al.'s four-buyer instance

Jin, Lu, Tang and Xiao report "`AR(vᵢ) ≈ 1.0000` for each `i ∈ {0, 1, 2, 3}`, and thus
`AR ≈ 1.0000`" for their four-buyer instance (proof of Theorem 3), at the tops `v₀ = ∞`,
`v₁ = 1.8512`, `v₂ = 0.9700` and `v₃ = 0.7231`. The candidate `v₁` earns
the rational `5568713891 / 5568750000 ≈ 0.9999935` (`jinFour_reserveRevenue_v₁`). This file
computes the other two exactly, as closed forms with logarithms of rationals, and brackets them.
It uses the layer-cake formula `AR(r) = r P(H ≥ r) + ∫_r^∞ P(S > t) dt` for a reserve `r ≥ 0`,
with `H` the highest and `S` the second-highest value (`anonymousReserveRevenue_eq`). This is
the form of the proof of Jin et al., Lemma 7. The lemma itself prints the first term as
`r (1 - D₁(r)) = r P(H > r)`, which differs at an atom of `H` at `r`: at `r = v₃` the last buyer's
value is exactly `v₃`, so `P(H ≥ v₃) = 1` while `P(H > v₃) < 1`.

* `jinFour_reserveRevenue_v₂_eq`, `jinFour_reserveRevenue_v₂_mem`: the reserve `v₂` earns
  `v₂ (1 - v₂³ / ((v₂ + 1)(v₂ + r₁)(v₂ + r₂))) + c log z`, in `(0.9999901, 0.9999902)`;
* `jinFour_reserveRevenue_v₃_eq`, `jinFour_reserveRevenue_v₃_mem`: the reserve `v₃` earns
  `v₃ - Σ_{i=0}^{2} Aᵢ log zᵢ + c log z`, in `(1.0000063, 1.0000064)`.

Here `r₀ = 1` (the scale of `TRI(∞)`), `r₁ = 1688063 / 2213125` and `r₂ = 297693 / 193100` are the
scales of the two triangular buyers, `c = r₁ / (r₁ - 1) = -1688063 / 525062`,
`z = ((v₁ + 1)(v₂ + r₁)) / ((v₁ + r₁)(v₂ + 1)) = 13667206707 / 14245562500`,
`zᵢ = (v₃ + rᵢ) / (v₂ + rᵢ)`, and `Aᵢ` are the partial-fraction coefficients of `jinFourLow`, the
tail of the second-highest value for `v₃ < t < v₂`.

So the three finite candidate reserves round to the published `1.0000`, the best of these three
is `v₃`, and the anonymous reserve benchmark is at least `1.0000063`, strictly above `1`
(`jinFour_one_lt_reserveBenchmark`). That no reserve outside the three candidates earns more
(Jin et al., Lemma 9) is not proved here, so the benchmark is bracketed, not computed; the grid
certificate bounds every reserve `r ≥ 0` by `1.002` (`jinFour_reserveRevenue_le`).

The logarithms are bracketed by their Taylor polynomials at `1` with ten terms and a bound on
the absolute error (`log_mem_taylor_ten`).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, proof of Theorem 3 and Lemma 7 of the
author version, arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory Filter
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## Layer-cake pieces -/

section LayerCake

variable {n : ℕ} [Nonempty (Fin n)]

omit [Nonempty (Fin n)] in
/-- For probability laws `μ i` and a reserve `r > 0`, the inclusive sale probability is
`P(r ≤ highestBid) = 1 - ∏ i, μ i (Iio r)`, a tie at the reserve buying, under the product law
`Measure.pi μ`, written as `ENNReal.ofReal` of a real number. -/
theorem pi_le_highestBid_eq_ofReal (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {r : ℝ} (hr : 0 < r) :
    Measure.pi μ {b | r ≤ highestBid b} = ENNReal.ofReal (1 - ∏ i, (μ i).real (Iio r)) := by
  rw [pi_le_highestBid μ hr, ENNReal.ofReal_sub _
    (Finset.prod_nonneg fun i _ => measureReal_nonneg), ENNReal.ofReal_one,
    ENNReal.ofReal_prod_of_nonneg fun i _ => measureReal_nonneg]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (ofReal_measureReal (measure_ne_top _ _)).symm

/-- For probability laws `μ i` with `secondHighestBid ≤ K` almost surely and a reserve `r ≥ 0`:
if `P(r ≤ highestBid) = ofReal s` with `s ≥ 0`, and `∫⁻ t in Ioi r, P(t < secondHighestBid) =
ofReal I` with `I ≥ 0`, then the expected receipt of the second-price auction with reserve `r` is
`r s + I`. The sale probability is inclusive and the tail of the second-highest value is
strict, as in the proof of Lemma 7 of Jin, Lu, Tang and Xiao; the lemma as printed has the
strict sale probability `1 - D₁(r)`, which differs when the highest value has an atom at `r`.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §4, proof of Lemma 7, credited there to
Cesa-Bianchi et al. The proof counts ties at the reserve as sales. -/
theorem integral_reserveReceipt_eq_of_layers (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {K r s I : ℝ}
    (htop : ∀ᵐ b ∂Measure.pi μ, secondHighestBid b ≤ K) (hr : 0 ≤ r)
    (hs : Measure.pi μ {b | r ≤ highestBid b} = ENNReal.ofReal s) (hs0 : 0 ≤ s)
    (hI : ∫⁻ t in Ioi r, Measure.pi μ {b | t < secondHighestBid b} = ENNReal.ofReal I)
    (hI0 : 0 ≤ I) :
    ∫ b, reserveReceipt r b ∂Measure.pi μ = r * s + I := by
  have h := anonymousReserveRevenue_eq μ hr
  rw [hs, hI, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add (mul_nonneg hr hs0) hI0,
    anonymousReserveRevenue_eq_ofReal_integral μ htop hr] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun b => reserveReceipt_nonneg hr b)
    (add_nonneg (mul_nonneg hr hs0) hI0)).mp h

end LayerCake

/-- For `a ≤ b` and `f` continuous on `[a, b]` and nonnegative on `(a, b)`, the lower integral
`∫⁻ t in Ioo a b, ofReal (f t)` equals `ofReal (∫ t in a..b, f t)`. -/
theorem lintegral_Ioo_ofReal_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Ioo a b, 0 ≤ f t) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h0)),
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- For `a ≤ c`, `∫⁻ t in Ioi a, g t = ∫⁻ t in Ioo a c, g t + ∫⁻ t in Ioi c, g t`: the point `c`
is null for the Lebesgue measure. -/
theorem setLIntegral_Ioi_split (g : ℝ → ℝ≥0∞) {a c : ℝ} (hac : a ≤ c) :
    ∫⁻ t in Ioi a, g t = (∫⁻ t in Ioo a c, g t) + ∫⁻ t in Ioi c, g t := by
  rw [← Ioc_union_Ioi_eq_Ioi hac, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]

/-- For `0 < y ≤ 1`, put `P = -Σ_{i=1}^{10} (1 - y)ⁱ / i`. Then `P - (1 - y)¹¹ / y ≤ log y` and
`log y ≤ P + (1 - y)¹¹ / y`; the term `(1 - y)¹¹ / y` bounds the absolute error `|log y - P|`. -/
theorem log_mem_taylor_ten {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    -(∑ i ∈ Finset.range 10, (1 - y) ^ (i + 1) / (i + 1)) - (1 - y) ^ 11 / y ≤ Real.log y ∧
      Real.log y ≤ -(∑ i ∈ Finset.range 10, (1 - y) ^ (i + 1) / (i + 1)) + (1 - y) ^ 11 / y := by
  have hx : |1 - y| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 10
  rw [sub_sub_cancel, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - y), sub_sub_cancel] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-! ## The four-buyer tails -/

/-- The rational function `Σ_{i=0}^{2} Aᵢ / (t + rᵢ)` with `r₀ = 1`, `r₁ = 1688063 / 2213125`,
`r₂ = 297693 / 193100`, `A₀ = 984796785925 / 54917809766`,
`A₁ = -1398542477521541417 / 174775736790655150` and
`A₂ = -345727658664331812 / 34815542999007725`: for `t > 0` it is
`(e₂ t + e₃) / ((t + 1)(t + r₁)(t + r₂))`, where `e₂ = r₁ + r₂ + r₁ r₂` and `e₃ = r₁ r₂`
(`jinFourLow_eq`). It is defined for every real `t`: each summand whose denominator is zero is
assigned the value zero, and the other summands are kept, so at `t = -1` the value is
`A₁ / (r₁ - 1) + A₂ / (r₂ - 1)`. For `v₃ = 0.7231 < t < v₂ = 0.9700` it is the tail
`P(t < secondHighestBid)` of the four-buyer instance (`jinFour_secondTail_low`); it is not the
tail at `t = 1/2` (the last buyer, of value `v₃`, then always exceeds `t`) or at `t = v₂`. -/
noncomputable def jinFourLow (t : ℝ) : ℝ :=
  984796785925 / 54917809766 / (t + 1) +
    -1398542477521541417 / 174775736790655150 / (t + 1688063 / 2213125) +
      -345727658664331812 / 34815542999007725 / (t + 297693 / 193100)

/-- The rational function `r₁ / ((t + 1)(t + r₁))` with `r₁ = 1688063 / 2213125`, defined for every
real `t`: a quotient with denominator zero is assigned the value zero, so the value at `t = -1`
and at `t = -r₁` is `0`. For `0.9700 ≤ t < 1.8512` it is the strict tail
`P(t < secondHighestBid)` of the instance, where only buyers `0` and `1` can exceed `t`
(`jinFour_secondTail_mid`); at `t = v₁` the tail is
`0` (`jinFour_secondTail_high`) while this function is positive. -/
noncomputable def jinFourMid (t : ℝ) : ℝ :=
  1688063 / 2213125 / ((t + 1) * (t + 1688063 / 2213125))

theorem jinFourLow_eq {t : ℝ} (ht : 0 < t) :
    jinFourLow t = ((1 * (1688063 / 2213125) + 1 * (297693 / 193100) +
      1688063 / 2213125 * (297693 / 193100)) * t + 1 * (1688063 / 2213125) * (297693 / 193100)) /
        ((t + 1) * (t + 1688063 / 2213125) * (t + 297693 / 193100)) := by
  have h1 : t + 1 ≠ 0 := by positivity
  have h2 : t + 1688063 / 2213125 ≠ 0 := by positivity
  have h3 : t + 297693 / 193100 ≠ 0 := by positivity
  unfold jinFourLow
  field_simp
  ring

theorem jinFourLow_pos {t : ℝ} (ht : 0 < t) : 0 < jinFourLow t := by
  rw [jinFourLow_eq ht]; positivity

private theorem jinFour_cdf0 {t : ℝ} (ht : 0 < t) :
    (jinFourLaws 0 (Iic t)).toReal = t / (t + 1) := by
  change triangularInfLaw.real (Iic t) = _
  exact triangularInfLaw_real_Iic ht.le

private theorem jinFour_cdf1_lt {t : ℝ} (ht : 0 < t) (h : t < 1157 / 625) :
    (jinFourLaws 1 (Iic t)).toReal = t / (t + 1688063 / 2213125) := by
  change (triLaw jinFourθ₁).real (Iic t) = _
  rw [triLaw_real_Iic_eq _ ht.le, ite_eq_right (by simp only [jinFourθ₁]; linarith)]
  rfl

private theorem jinFour_cdf2_lt {t : ℝ} (ht : 0 < t) (h : t < 97 / 100) :
    (jinFourLaws 2 (Iic t)).toReal = t / (t + 297693 / 193100) := by
  change (triLaw jinFourθ₂).real (Iic t) = _
  rw [triLaw_real_Iic_eq _ ht.le, ite_eq_right (by simp only [jinFourθ₂]; linarith)]
  rfl

private theorem jinFour_cdf2_ge {t : ℝ} (ht : 0 < t) (h : 97 / 100 ≤ t) :
    (jinFourLaws 2 (Iic t)).toReal = 1 := by
  change (triLaw jinFourθ₂).real (Iic t) = _
  rw [triLaw_real_Iic_eq _ ht.le, ite_eq_left (by simp only [jinFourθ₂]; linarith)]

private theorem jinFour_cdf3_ge {t : ℝ} (h : 7231 / 10000 ≤ t) :
    (jinFourLaws 3 (Iic t)).toReal = 1 := by
  change (Measure.dirac (7231 / 10000 : ℝ)).real (Iic t) = _
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, h]

private theorem jinFour_second_expand (g : Fin 4 → ℝ) :
    ∏ i, g i + ∑ i, (1 - g i) * ∏ j ∈ Finset.univ.erase i, g j =
      g 0 * g 1 * g 2 * g 3 + (1 - g 0) * (g 1 * g 2 * g 3) + (1 - g 1) * (g 0 * g 2 * g 3) +
        (1 - g 2) * (g 0 * g 1 * g 3) + (1 - g 3) * (g 0 * g 1 * g 2) := by
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [Fin.prod_univ_four, Fin.sum_univ_four, e0, e1, e2, e3]
  simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_singleton]
  ring

/-- For `0.7231 < t < 0.9700`, the tail of the second-highest value under the four-buyer law is
`P(t < secondHighestBid) = ofReal (jinFourLow t)`. -/
theorem jinFour_secondTail_low {t : ℝ} (h3 : 7231 / 10000 < t) (h2 : t < 97 / 100) :
    Measure.pi jinFourLaws {b | t < secondHighestBid b} = ENNReal.ofReal (jinFourLow t) := by
  have ht : 0 < t := lt_trans (by norm_num) h3
  rw [pi_lt_secondHighestBid_eq jinFourLaws ht.le,
    jinFour_second_expand fun i => (jinFourLaws i (Iic t)).toReal]
  rw [jinFour_cdf0 ht, jinFour_cdf1_lt ht (by linarith), jinFour_cdf2_lt ht h2,
    jinFour_cdf3_ge h3.le, jinFourLow_eq ht]
  congr 1
  have h1 : t + 1 ≠ 0 := by positivity
  have h2' : t + 1688063 / 2213125 ≠ 0 := by positivity
  have h3' : t + 297693 / 193100 ≠ 0 := by positivity
  field_simp
  ring

/-- For `0.9700 ≤ t < 1.8512`, including the atom at `t = 0.9700`, the strict second-bid tail is
`P(t < secondHighestBid) = ofReal (jinFourMid t) = ofReal (r₁ / ((t + 1)(t + r₁)))` under the
four independent buyer laws, where `r₁ = 1688063 / 2213125`. -/
theorem jinFour_secondTail_mid {t : ℝ} (h2 : 97 / 100 ≤ t) (h1 : t < 1157 / 625) :
    Measure.pi jinFourLaws {b | t < secondHighestBid b} = ENNReal.ofReal (jinFourMid t) := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h2
  rw [pi_lt_secondHighestBid_eq jinFourLaws ht.le,
    jinFour_second_expand fun i => (jinFourLaws i (Iic t)).toReal]
  rw [jinFour_cdf0 ht, jinFour_cdf1_lt ht h1, jinFour_cdf2_ge ht h2,
    jinFour_cdf3_ge (by linarith)]
  congr 1
  unfold jinFourMid
  have h1' : t + 1 ≠ 0 := by positivity
  have h2' : t + 1688063 / 2213125 ≠ 0 := by positivity
  field_simp
  ring

/-- For `t ≥ v₁`, the second-highest value almost surely does not exceed `t`: only the unbounded
`TRI(∞)` buyer can, and a second value above every finite top would need two such buyers. -/
theorem jinFour_secondTail_high {t : ℝ} (h1 : 1157 / 625 ≤ t) :
    Measure.pi jinFourLaws {b | t < secondHighestBid b} = 0 := by
  refine measure_mono_null (fun b hb => ?_) (ae_iff.mp jinFour_price_le)
  simp only [mem_ofPred_eq, not_le]
  exact lt_of_le_of_lt h1 hb

/-! ## The integrals -/

private theorem hasDerivAt_log_add {c t : ℝ} (h : t + c ≠ 0) :
    HasDerivAt (fun x => Real.log (x + c)) (1 / (t + c)) t := by
  have := ((hasDerivAt_id t).add_const c).log h
  simpa using this

/-- `∫ t in v₂..v₁, jinFourMid t = c log z` with `c = r₁ / (r₁ - 1) = -1688063 / 525062` and
`z = ((v₁ + 1)(v₂ + r₁)) / ((v₁ + r₁)(v₂ + 1)) = 13667206707 / 14245562500`, where
`v₂ = 97 / 100`, `v₁ = 1157 / 625` and `r₁ = 1688063 / 2213125`. -/
theorem jinFour_mid_integral :
    ∫ t in (97 / 100 : ℝ)..1157 / 625, jinFourMid t =
      -1688063 / 525062 * Real.log (13667206707 / 14245562500) := by
  have hpos : ∀ x ∈ uIcc (97 / 100 : ℝ) (1157 / 625), 0 < x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact lt_of_lt_of_le (by norm_num) hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -1688063 / 525062 * (Real.log (t + 1) - Real.log (t + 1688063 / 2213125)))]
  · rw [← mul_sub]
    congr 1
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · intro x hx
    have hx0 := hpos x hx
    have hd := ((hasDerivAt_log_add (c := 1) (by positivity : x + 1 ≠ 0)).sub
      (hasDerivAt_log_add (c := 1688063 / 2213125) (by positivity))).const_mul
        (-1688063 / 525062 : ℝ)
    convert hd using 1
    unfold jinFourMid
    have h1 : x + 1 ≠ 0 := by positivity
    have h2 : x + 1688063 / 2213125 ≠ 0 := by positivity
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
    have := hpos x hx
    positivity

/-- `∫ t in v₃..v₂, jinFourLow t = -(A₀ log z₀ + A₁ log z₁ + A₂ log z₂)` with
`zᵢ = (v₃ + rᵢ) / (v₂ + rᵢ)`: `z₀ = 17231 / 19700`, `z₁ = 17537993 / 20452236` and
`z₂ = 43732361 / 48500000`, where `v₃ = 7231 / 10000` and `v₂ = 97 / 100`. The coefficients are
`A₀ = 984796785925 / 54917809766`, `A₁ = -1398542477521541417 / 174775736790655150`, and
`A₂ = -345727658664331812 / 34815542999007725`. -/
theorem jinFour_low_integral :
    ∫ t in (7231 / 10000 : ℝ)..97 / 100, jinFourLow t =
      -(984796785925 / 54917809766 * Real.log (17231 / 19700) +
        -1398542477521541417 / 174775736790655150 * Real.log (17537993 / 20452236) +
          -345727658664331812 / 34815542999007725 * Real.log (43732361 / 48500000)) := by
  have hpos : ∀ x ∈ uIcc (7231 / 10000 : ℝ) (97 / 100), 0 < x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact lt_of_lt_of_le (by norm_num) hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => 984796785925 / 54917809766 * Real.log (t + 1) +
      -1398542477521541417 / 174775736790655150 * Real.log (t + 1688063 / 2213125) +
        -345727658664331812 / 34815542999007725 * Real.log (t + 297693 / 193100))]
  · have k0 : Real.log (17231 / 19700) = Real.log (7231 / 10000 + 1) - Real.log (97 / 100 + 1) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have k1 : Real.log (17537993 / 20452236) =
        Real.log (7231 / 10000 + 1688063 / 2213125) - Real.log (97 / 100 + 1688063 / 2213125) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have k2 : Real.log (43732361 / 48500000) =
        Real.log (7231 / 10000 + 297693 / 193100) - Real.log (97 / 100 + 297693 / 193100) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [k0, k1, k2]
    ring
  · intro x hx
    have hx0 := hpos x hx
    have hd := (((hasDerivAt_log_add (c := 1) (by positivity : x + 1 ≠ 0)).const_mul
      (984796785925 / 54917809766 : ℝ)).add
      ((hasDerivAt_log_add (c := 1688063 / 2213125) (by positivity)).const_mul
        (-1398542477521541417 / 174775736790655150 : ℝ))).add
      ((hasDerivAt_log_add (c := 297693 / 193100) (by positivity)).const_mul
        (-345727658664331812 / 34815542999007725 : ℝ))
    convert hd using 1
    unfold jinFourLow
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    unfold jinFourLow
    refine ((ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_).add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_)).add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_) <;>
    · have := hpos x hx
      positivity

theorem jinFourMid_pos {t : ℝ} (ht : 0 < t) : 0 < jinFourMid t := by
  unfold jinFourMid; positivity

/-! ## The revenues -/

/-- **The reserve `v₂ = 97 / 100` earns** `v₂ s + c log z` for the four independent buyers, where
`s = 1 - v₂³ / ((v₂ + 1)(v₂ + r₁)(v₂ + r₂)) = 540027927361 / 604363573800`,
`c = r₁ / (r₁ - 1) = -1688063 / 525062` and
`z = ((v₁ + 1)(v₂ + r₁)) / ((v₁ + r₁)(v₂ + 1)) = 13667206707 / 14245562500`, with
`v₁ = 1157 / 625`, `r₁ = 1688063 / 2213125` and `r₂ = 297693 / 193100`.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3 (parameters and
rounded revenues). The exact calculations here use the printed parameters as rationals. -/
theorem jinFour_reserveRevenue_v₂_eq :
    ∫ b, reserveReceipt (97 / 100) b ∂Measure.pi jinFourLaws =
      97 / 100 * (540027927361 / 604363573800) +
        -1688063 / 525062 * Real.log (13667206707 / 14245562500) := by
  have hcont : ContinuousOn jinFourMid (Icc (97 / 100) (1157 / 625)) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => by
      have : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
      positivity
  have hI : ∫⁻ t in Ioi (97 / 100 : ℝ), Measure.pi jinFourLaws {b | t < secondHighestBid b} =
      ENNReal.ofReal (∫ t in (97 / 100 : ℝ)..1157 / 625, jinFourMid t) := by
    rw [setLIntegral_Ioi_split _ (by norm_num : (97 / 100 : ℝ) ≤ 1157 / 625),
      setLIntegral_congr_fun measurableSet_Ioi
        (fun t (ht : t ∈ Ioi _) => jinFour_secondTail_high (le_of_lt ht)), lintegral_zero]
    simp only [add_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo
        (fun t (ht : t ∈ Ioo _ _) => jinFour_secondTail_mid ht.1.le ht.2),
      lintegral_Ioo_ofReal_eq (by norm_num) hcont fun t ht =>
        (jinFourMid_pos (lt_trans (by norm_num) ht.1)).le]
  -- The coefficient `s` is the inclusive sale probability `P(v₂ ≤ highestBid)`.
  have hs : Measure.pi jinFourLaws {b | (97 / 100 : ℝ) ≤ highestBid b} =
      ENNReal.ofReal (540027927361 / 604363573800) := by
    rw [pi_le_highestBid_eq_ofReal jinFourLaws (by norm_num), Fin.prod_univ_four]
    congr 1
    have c0 : (jinFourLaws 0).real (Iio (97 / 100)) = 97 / 100 / (97 / 100 + 1) := by
      change triangularInfLaw.real (Iio _) = _
      exact triangularInfLaw_real_Iio (by norm_num)
    have c1 : (jinFourLaws 1).real (Iio (97 / 100)) =
        97 / 100 / (97 / 100 + 1688063 / 2213125) := by
      change (triLaw jinFourθ₁).real (Iio _) = _
      rw [triLaw_real_Iio_eq _ (by norm_num)]
      norm_num [jinFourθ₁]
    have c2 : (jinFourLaws 2).real (Iio (97 / 100)) = 97 / 100 / (97 / 100 + 297693 / 193100) := by
      change (triLaw jinFourθ₂).real (Iio _) = _
      rw [triLaw_real_Iio_eq _ (by norm_num)]
      norm_num [jinFourθ₂]
    have c3 : (jinFourLaws 3).real (Iio (97 / 100)) = 1 := by
      change (Measure.dirac (7231 / 10000 : ℝ)).real (Iio _) = _
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
      norm_num
    rw [c0, c1, c2, c3]
    norm_num
  rw [integral_reserveReceipt_eq_of_layers jinFourLaws jinFour_price_le (by norm_num) hs
    (by norm_num) hI (intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      (jinFourMid_pos (lt_of_lt_of_le (by norm_num) ht.1)).le), jinFour_mid_integral]

/-- **The reserve `v₃ = 7231 / 10000` earns** `v₃ - (A₀ log z₀ + A₁ log z₁ + A₂ log z₂) + c log z`
for the four independent buyers. The constants are
`A₀ = 984796785925 / 54917809766`, `A₁ = -1398542477521541417 / 174775736790655150`,
`A₂ = -345727658664331812 / 34815542999007725`, `z₀ = 17231 / 19700`,
`z₁ = 17537993 / 20452236`, `z₂ = 43732361 / 48500000`, `c = -1688063 / 525062`, and
`z = 13667206707 / 14245562500`. This states the expected receipt at the fixed reserve `v₃`,
not a sale-probability equality or a claim that `v₃` is the best reserve.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3 (parameters and
rounded revenues). The exact calculations here use the printed parameters as rationals. -/
theorem jinFour_reserveRevenue_v₃_eq :
    ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws =
      7231 / 10000 -
        (984796785925 / 54917809766 * Real.log (17231 / 19700) +
          -1398542477521541417 / 174775736790655150 * Real.log (17537993 / 20452236) +
            -345727658664331812 / 34815542999007725 * Real.log (43732361 / 48500000)) +
        -1688063 / 525062 * Real.log (13667206707 / 14245562500) := by
  have hcl : ContinuousOn jinFourLow (Icc (7231 / 10000) (97 / 100)) := by
    unfold jinFourLow
    refine ((ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_).add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_)).add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_) <;>
    · have : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
      positivity
  have hcm : ContinuousOn jinFourMid (Icc (97 / 100) (1157 / 625)) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => by
      have : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
      positivity
  have hI : ∫⁻ t in Ioi (7231 / 10000 : ℝ),
      Measure.pi jinFourLaws {b | t < secondHighestBid b} =
      ENNReal.ofReal (∫ t in (7231 / 10000 : ℝ)..97 / 100, jinFourLow t) +
        ENNReal.ofReal (∫ t in (97 / 100 : ℝ)..1157 / 625, jinFourMid t) := by
    rw [setLIntegral_Ioi_split _ (by norm_num : (7231 / 10000 : ℝ) ≤ 97 / 100),
      setLIntegral_Ioi_split _ (by norm_num : (97 / 100 : ℝ) ≤ 1157 / 625),
      setLIntegral_congr_fun measurableSet_Ioi
        (fun t (ht : t ∈ Ioi _) => jinFour_secondTail_high (le_of_lt ht)), lintegral_zero]
    simp only [add_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo
        (fun t (ht : t ∈ Ioo _ _) => jinFour_secondTail_mid ht.1.le ht.2),
      setLIntegral_congr_fun measurableSet_Ioo
        (fun t (ht : t ∈ Ioo _ _) => jinFour_secondTail_low ht.1 ht.2),
      lintegral_Ioo_ofReal_eq (by norm_num) hcl fun t ht =>
        (jinFourLow_pos (lt_trans (by norm_num) ht.1)).le,
      lintegral_Ioo_ofReal_eq (by norm_num) hcm fun t ht =>
        (jinFourMid_pos (lt_trans (by norm_num) ht.1)).le]
  have hl0 : 0 ≤ ∫ t in (7231 / 10000 : ℝ)..97 / 100, jinFourLow t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      (jinFourLow_pos (lt_of_lt_of_le (by norm_num) ht.1)).le
  have hm0 : 0 ≤ ∫ t in (97 / 100 : ℝ)..1157 / 625, jinFourMid t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      (jinFourMid_pos (lt_of_lt_of_le (by norm_num) ht.1)).le
  rw [← ENNReal.ofReal_add hl0 hm0] at hI
  -- The last buyer's value is exactly `v₃`, so the inclusive sale probability is `1`.
  have hs : Measure.pi jinFourLaws {b | (7231 / 10000 : ℝ) ≤ highestBid b} =
      ENNReal.ofReal 1 := by
    rw [pi_le_highestBid_eq_ofReal jinFourLaws (by norm_num), Fin.prod_univ_four]
    congr 1
    have c3 : (jinFourLaws 3).real (Iio (7231 / 10000)) = 0 := by
      change (Measure.dirac (7231 / 10000 : ℝ)).real (Iio _) = _
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
    rw [c3, mul_zero, sub_zero]
  rw [integral_reserveReceipt_eq_of_layers jinFourLaws jinFour_price_le (by norm_num) hs
    zero_le_one hI (add_nonneg hl0 hm0), jinFour_low_integral, jinFour_mid_integral]
  ring

/-! ## Brackets -/

private theorem log_zA_mem :
    Real.log (13667206707 / 14245562500) ∈ Icc
      (-(∑ i ∈ Finset.range 10, (1 - 13667206707 / 14245562500 : ℝ) ^ (i + 1) / (i + 1)) -
        (1 - 13667206707 / 14245562500 : ℝ) ^ 11 / (13667206707 / 14245562500))
      (-(∑ i ∈ Finset.range 10, (1 - 13667206707 / 14245562500 : ℝ) ^ (i + 1) / (i + 1)) +
        (1 - 13667206707 / 14245562500 : ℝ) ^ 11 / (13667206707 / 14245562500)) :=
  log_mem_taylor_ten (by norm_num) (by norm_num)

/-- `AR(v₂) ∈ (0.9999901, 0.9999902)`: it rounds to the published `1.0000`.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3 (parameters and
rounded revenues). The exact calculations here use the printed parameters as rationals. -/
theorem jinFour_reserveRevenue_v₂_mem :
    ∫ b, reserveReceipt (97 / 100) b ∂Measure.pi jinFourLaws ∈
      Ioo (9999901 / 10000000) (9999902 / 10000000) := by
  rw [jinFour_reserveRevenue_v₂_eq]
  have h := log_zA_mem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mem_Icc] at h
  norm_num at h
  constructor <;> nlinarith [h.1, h.2]

/-- `AR(v₃) ∈ (1.0000063, 1.0000064)`: it rounds to the published `1.0000` and exceeds `1`.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3 (parameters and
rounded revenues). The exact calculations here use the printed parameters as rationals. -/
theorem jinFour_reserveRevenue_v₃_mem :
    ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws ∈
      Ioo (10000063 / 10000000) (10000064 / 10000000) := by
  rw [jinFour_reserveRevenue_v₃_eq]
  have hA := log_zA_mem
  have h0 := log_mem_taylor_ten (y := 17231 / 19700) (by norm_num) (by norm_num)
  have h1 := log_mem_taylor_ten (y := 17537993 / 20452236) (by norm_num) (by norm_num)
  have h2 := log_mem_taylor_ten (y := 43732361 / 48500000) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mem_Icc] at hA h0 h1 h2
  norm_num at hA h0 h1 h2
  constructor <;> nlinarith [hA.1, hA.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- Of the three finite candidate reserves, `v₃` earns the most: `AR(v₂) < AR(v₁) < AR(v₃)`. This
compares these three fixed reserves only, not every reserve. -/
theorem jinFour_candidates_order :
    ∫ b, reserveReceipt (97 / 100) b ∂Measure.pi jinFourLaws <
        ∫ b, reserveReceipt (1157 / 625) b ∂Measure.pi jinFourLaws ∧
      ∫ b, reserveReceipt (1157 / 625) b ∂Measure.pi jinFourLaws <
        ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws := by
  have h2 := jinFour_reserveRevenue_v₂_mem
  have h3 := jinFour_reserveRevenue_v₃_mem
  rw [jinFour_reserveRevenue_v₁]
  exact ⟨by linarith [h2.2], by linarith [h3.1]⟩

/-- **The anonymous reserve benchmark exceeds `1`** (by at least `6.3 · 10⁻⁶`, at `v₃`), and is
at most `1.002`. -/
theorem jinFour_one_lt_reserveBenchmark :
    ENNReal.ofReal (10000063 / 10000000) ≤ anonymousReserveBenchmark jinFourLaws ∧
      anonymousReserveBenchmark jinFourLaws ≤ ENNReal.ofReal (501 / 500) := by
  refine ⟨le_trans ?_ (ofReal_integral_reserveReceipt_le_benchmark jinFourLaws
    (by norm_num : (0 : ℝ) ≤ 7231 / 10000)), (jinFour_reserveBenchmark_mem).2⟩
  exact ENNReal.ofReal_le_ofReal jinFour_reserveRevenue_v₃_mem.1.le

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
