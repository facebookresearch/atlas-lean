/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue
import MathlibExt.GameTheory.MechanismDesign.UniformTwoSequentialPostedPrice
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact buyer laws for the worked examples of Units 3 and 4

Each expected receipt below is an integral of the repository's receipt functions,
`anonymousReceipt` (a common posted price; a value equal to the price buys) and `reserveReceipt`
(the second-price auction with a reserve; a bid equal to the reserve sells), against the product
`Measure.pi` of the stated independent laws.

* **Unit 3, Problem 3.2.** Buyer `0` is uniform on `[0, 1]`, buyer `1` is `1/2` or `1` with
  probability `1/2` each. At a price `p ≥ 0` the expected receipt is `p` on `[0, 1/2]`,
  `p (1 - p/2)` on `(1/2, 1]` and `0` above `1`. The best receipt over prices `p ≥ 0` is `1/2`,
  reached exactly at `p = 1/2` and `p = 1`. On `(1/2, 1]` the receipt is strictly increasing,
  with left-hand slope zero at `p = 1`; it is zero for every `p > 1`. Using the right-continuous
  distribution
  functions into `p (1 - F₀(p) F₁(p))` gives `3/8` at `p = 1/2`, not the receipt `1/2`.
* **Unit 4, Problem 4.1.** Independent `B₁ ∈ {0, 1}` with `P(B₁ = 1) = 1/2` and `B₂ ∈ {0, 2}` with
  `P(B₂ = 2) = 1/3`. The reserves `0, 1/2, 1, 2, 3` earn `1/6, 5/12, 2/3, 2/3, 0`; at `r = 1` and
  `r = 2` a value equal to the reserve sells. The distribution-function formula at the top atom
  `r = 2` gives `0`, not `2/3`.
* **Unit 4, Problem 4.5.** Two independent buyers with the standard Pareto law of tail `1/t` on
  `[1, ∞)` (Mathlib's `paretoMeasure 1 1`). Each value has infinite mean, yet the reserve `1` earns
  exactly `2`, and the receipt is integrable.

The examples and their numbers are those of the course *Simple versus optimal mechanisms*
([Unit 3 notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-03-sale-events-atoms-and-coupling.md),
Problem 3.2; [Unit 4 notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-04-order-statistics-and-competition-payments.md), Problems 4.1 and 4.5).
-/

open MeasureTheory Set ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.Probability.OrderStatistics
open scoped ENNReal

namespace MathlibExtTest.GameTheory.MechanismDesign.ReceiptExamples

/-! ## Two-point laws -/

/-- The law of a value equal to `a` with probability `p` and to `b` otherwise. -/
private noncomputable def twoPoint (a b p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b

private instance (a b p : ℝ) : IsFiniteMeasure (twoPoint a b p) :=
  ⟨by simp [twoPoint, ENNReal.add_lt_top]⟩

private theorem twoPoint_univ {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoPoint a b p univ = 1 := by
  have h : twoPoint a b p univ = ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by simp [twoPoint]
  rw [h, ← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

open Classical in
private theorem twoPoint_real {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (twoPoint a b p).real s = (if a ∈ s then p else 0) + (if b ∈ s then 1 - p else 0) := by
  have h1 : 0 ≤ 1 - p := by linarith
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
    simp [twoPoint, measureReal_def, Measure.dirac_apply' _ hs, ha, hb, ENNReal.toReal_add, hp0, h1]

private theorem lintegral_twoPoint (a b p : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂twoPoint a b p = ENNReal.ofReal p * f a + ENNReal.ofReal (1 - p) * f b := by
  rw [twoPoint, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

/-! ## Unit 3, Problem 3.2: a uniform buyer and a buyer with two atoms -/

/-- Buyer `0` uniform on `[0, 1]`; buyer `1` equal to `1/2` or `1` with probability `1/2` each. -/
private noncomputable def μ3 : Fin 2 → Measure ℝ :=
  ![volume.restrict (Icc (0 : ℝ) 1), twoPoint (1 / 2) 1 (1 / 2)]

private instance (i : Fin 2) : IsProbabilityMeasure (μ3 i) := by
  fin_cases i
  · exact ⟨by simp [μ3, Real.volume_Icc]⟩
  · exact ⟨twoPoint_univ (by norm_num) (by norm_num)⟩

/-- The expected receipt of the common price `p` under the product of the two laws. -/
private noncomputable def rev3 (p : ℝ) : ℝ := ∫ v, anonymousReceipt p v ∂Measure.pi μ3

private theorem rev3_eq (p : ℝ) :
    rev3 p = p * (1 - max 0 (min p 1) * (twoPoint (1 / 2) 1 (1 / 2)).real (Iio p)) := by
  rw [rev3, expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [μ3, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [uniformIcc_real_Iio]

/-- For `0 ≤ p ≤ 1/2` the item sells surely: the atom at `1/2` accepts. -/
theorem rev3_of_le_half {p : ℝ} (hp : p ≤ 1 / 2) : rev3 p = p := by
  rw [rev3_eq, twoPoint_real (by norm_num) (by norm_num) measurableSet_Iio]
  simp only [mem_Iio, show ¬ (1 / 2 : ℝ) < p by linarith, show ¬ (1 : ℝ) < p by linarith,
    ↓reduceIte]
  ring

theorem rev3_of_half_lt {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) : rev3 p = p * (1 - p / 2) := by
  rw [rev3_eq, twoPoint_real (by norm_num) (by norm_num) measurableSet_Iio]
  simp only [mem_Iio, hp, show ¬ (1 : ℝ) < p by linarith, ↓reduceIte]
  rw [min_eq_left hp1, max_eq_right (by linarith)]
  ring

theorem rev3_of_one_lt {p : ℝ} (hp : 1 < p) : rev3 p = 0 := by
  rw [rev3_eq, twoPoint_real (by norm_num) (by norm_num) measurableSet_Iio]
  simp only [mem_Iio, hp, show (1 / 2 : ℝ) < p by linarith, ↓reduceIte]
  rw [min_eq_right hp.le, max_eq_right zero_le_one]
  ring

/-- The receipt at the top atom is `1/2`, but every price strictly above it earns zero. -/
example : rev3 1 = 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → rev3 (1 + ε) = 0 := by
  constructor
  · rw [rev3_of_half_lt (by norm_num) le_rfl]; norm_num
  · intro ε hε
    exact rev3_of_one_lt (by linarith)

/-- **The best price.** Over prices `p ≥ 0` the greatest expected receipt is `1/2`. -/
example : IsGreatest (rev3 '' Ici 0) (1 / 2) := by
  refine ⟨⟨1 / 2, by norm_num, rev3_of_le_half le_rfl⟩, ?_⟩
  rintro _ ⟨p, hp0, rfl⟩
  rcases le_or_gt p (1 / 2) with h | h
  · rw [rev3_of_le_half h]; exact h
  rcases le_or_gt p 1 with h1 | h1
  · rw [rev3_of_half_lt h h1]; nlinarith [sq_nonneg (p - 1)]
  · rw [rev3_of_one_lt h1]; norm_num

/-- **Both maximizers.** A price `p ≥ 0` earns `1/2` exactly when `p = 1/2` or `p = 1`. -/
example {p : ℝ} (hp0 : 0 ≤ p) : rev3 p = 1 / 2 ↔ p = 1 / 2 ∨ p = 1 := by
  constructor
  · intro h
    rcases le_or_gt p (1 / 2) with h2 | h2
    · rw [rev3_of_le_half h2] at h; exact Or.inl h
    rcases le_or_gt p 1 with h1 | h1
    · rw [rev3_of_half_lt h2 h1] at h
      have : (p - 1) ^ 2 = 0 := by nlinarith
      exact Or.inr (by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this])
    · rw [rev3_of_one_lt h1] at h; norm_num at h
  · rintro (rfl | rfl)
    · exact rev3_of_le_half le_rfl
    · rw [rev3_of_half_lt (by norm_num) le_rfl]; norm_num

/-- On `(1/2, 1]` the receipt is strictly increasing, although the derivative `1 - p` of
`p (1 - p/2)` vanishes at `p = 1`. -/
example : StrictMonoOn rev3 (Ioc (1 / 2) 1) := by
  intro a ha b hb hab
  rw [rev3_of_half_lt ha.1 ha.2, rev3_of_half_lt hb.1 hb.2]
  nlinarith [ha.2, hb.2]

/-- **Distribution-function control.** With the right-continuous distribution functions, the
formula `p (1 - F₀(p) F₁(p))` gives `3/8` at `p = 1/2`, while the actual receipt is `1/2`: the atom
of buyer `1` at the price accepts. -/
example : (1 / 2 : ℝ) * (1 - cdf (μ3 0) (1 / 2) * cdf (μ3 1) (1 / 2)) = 3 / 8 ∧
    rev3 (1 / 2) = 1 / 2 := by
  refine ⟨?_, rev3_of_le_half le_rfl⟩
  rw [cdf_eq_real, cdf_eq_real]
  have h0 : (μ3 0).real (Iic (1 / 2)) = 1 / 2 := by
    simp only [μ3, Matrix.cons_val_zero]
    rw [measureReal_restrict_apply measurableSet_Iic,
      show Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have h1 : (μ3 1).real (Iic (1 / 2)) = 1 / 2 := by
    simp only [μ3, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [twoPoint_real (by norm_num) (by norm_num) measurableSet_Iic]
    norm_num
  rw [h0, h1]
  norm_num

/-! ## Unit 4, Problem 4.1: reserves with atoms and ties -/

/-- `B₁ ∈ {0, 1}` with `P(B₁ = 1) = 1/2`, and `B₂ ∈ {0, 2}` with `P(B₂ = 2) = 1/3`. -/
private noncomputable def μ4 : Fin 2 → Measure ℝ := ![twoPoint 1 0 (1 / 2), twoPoint 2 0 (1 / 3)]

private instance (i : Fin 2) : IsProbabilityMeasure (μ4 i) := by
  fin_cases i
  · exact ⟨twoPoint_univ (by norm_num) (by norm_num)⟩
  · exact ⟨twoPoint_univ (by norm_num) (by norm_num)⟩

/-- The expected receipt of the reserve `r ≥ 0`, profile by profile. -/
private theorem rev4_eq {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue μ4 r =
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 3) *
          ENNReal.ofReal (reserveReceipt r ![1, 2]) + ENNReal.ofReal (1 - 1 / 3) *
          ENNReal.ofReal (reserveReceipt r ![1, 0])) +
        ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal (1 / 3) *
          ENNReal.ofReal (reserveReceipt r ![0, 2]) + ENNReal.ofReal (1 - 1 / 3) *
          ENNReal.ofReal (reserveReceipt r ![0, 0])) := by
  have hmp := measurePreserving_finTwoArrow_vec (twoPoint 1 0 (1 / 2)) (twoPoint 2 0 (1 / 3))
  have hf : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (reserveReceipt r (MeasurableEquiv.finTwoArrow.symm q)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_reserveReceipt hr).comp MeasurableEquiv.finTwoArrow.symm.measurable)
  rw [anonymousReserveRevenue, μ4]
  conv_lhs => arg 2; ext b; rw [← MeasurableEquiv.finTwoArrow.symm_apply_apply b]
  rw [hmp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
      (fun q => ENNReal.ofReal (reserveReceipt r (MeasurableEquiv.finTwoArrow.symm q))),
    lintegral_prod _ hf.aemeasurable]
  simp only [lintegral_twoPoint, MeasurableEquiv.finTwoArrow_symm_apply]
  rfl

/-- Collect the four profiles into one real number. -/
private theorem collect {x₁ x₂ x₃ x₄ : ℝ} (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄) :
    ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 3) * ENNReal.ofReal x₁ +
        ENNReal.ofReal (1 - 1 / 3) * ENNReal.ofReal x₂) +
      ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal (1 / 3) * ENNReal.ofReal x₃ +
        ENNReal.ofReal (1 - 1 / 3) * ENNReal.ofReal x₄) =
      ENNReal.ofReal ((x₁ + 2 * x₂ + x₃ + 2 * x₄) / 6) := by
  have e : (x₁ + 2 * x₂ + x₃ + 2 * x₄) / 6 = 1 / 2 * (1 / 3 * x₁ + (1 - 1 / 3) * x₂) +
      (1 - 1 / 2) * (1 / 3 * x₃ + (1 - 1 / 3) * x₄) := by ring
  have a1 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have a2 : (0 : ℝ) ≤ 1 - 1 / 3 := by norm_num
  have a3 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have a4 : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  rw [e, ENNReal.ofReal_add
      (mul_nonneg a3 (add_nonneg (mul_nonneg a1 h₁) (mul_nonneg a2 h₂)))
      (mul_nonneg a4 (add_nonneg (mul_nonneg a1 h₃) (mul_nonneg a2 h₄))),
    ENNReal.ofReal_mul a3, ENNReal.ofReal_mul a4,
    ENNReal.ofReal_add (mul_nonneg a1 h₁) (mul_nonneg a2 h₂),
    ENNReal.ofReal_add (mul_nonneg a1 h₃) (mul_nonneg a2 h₄),
    ENNReal.ofReal_mul a1, ENNReal.ofReal_mul a2, ENNReal.ofReal_mul a1, ENNReal.ofReal_mul a2]

private theorem receipt (r x y : ℝ) :
    reserveReceipt r ![x, y] = if r ≤ max x y then max r (min x y) else 0 := by
  rw [reserveReceipt_finTwo]; rfl

/-- **The five reserves.** `AR(0) = 1/6`, `AR(1/2) = 5/12`, `AR(1) = 2/3`, `AR(2) = 2/3`,
`AR(3) = 0`. At `r = 1` the profile `(1, 0)` sells at the tie, and at `r = 2` the profiles with
`B₂ = 2` do. -/
example : anonymousReserveRevenue μ4 0 = ENNReal.ofReal (1 / 6) ∧
    anonymousReserveRevenue μ4 (1 / 2) = ENNReal.ofReal (5 / 12) ∧
    anonymousReserveRevenue μ4 1 = ENNReal.ofReal (2 / 3) ∧
    anonymousReserveRevenue μ4 2 = ENNReal.ofReal (2 / 3) ∧
    anonymousReserveRevenue μ4 3 = ENNReal.ofReal 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [rev4_eq (by norm_num), receipt, receipt, receipt, receipt,
      collect (by norm_num [max_def, min_def]) (by norm_num [max_def, min_def])
        (by norm_num [max_def, min_def]) (by norm_num [max_def, min_def])]
    congr 1
    norm_num [max_def, min_def]

/-- **Tie control at the top atom.** The formula `r (1 - F₁(r) F₂(r))` with right-continuous
distribution functions gives `0` at `r = 2`; the actual receipt is `2/3`, because `B₂ = 2` sells
at the reserve `2`. -/
example : (2 : ℝ) * (1 - cdf (μ4 0) 2 * cdf (μ4 1) 2) = 0 ∧
    anonymousReserveRevenue μ4 2 = ENNReal.ofReal (2 / 3) := by
  constructor
  · have h0 : (μ4 0).real (Iic 2) = 1 := by
      simp only [μ4, Matrix.cons_val_zero]
      rw [twoPoint_real (by norm_num) (by norm_num) measurableSet_Iic]
      norm_num
    have h1 : (μ4 1).real (Iic 2) = 1 := by
      simp only [μ4, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [twoPoint_real (by norm_num) (by norm_num) measurableSet_Iic]
      norm_num
    rw [cdf_eq_real, cdf_eq_real, h0, h1]
    norm_num
  · rw [rev4_eq (by norm_num), receipt, receipt, receipt, receipt,
      collect (by norm_num [max_def, min_def]) (by norm_num [max_def, min_def])
        (by norm_num [max_def, min_def]) (by norm_num [max_def, min_def])]
    congr 1
    norm_num [max_def, min_def]

/-! ## Unit 4, Problem 4.5: two standard Pareto buyers -/

private instance : IsProbabilityMeasure (paretoMeasure 1 1) :=
  isProbabilityMeasure_paretoMeasure one_pos one_pos

private theorem pareto_Iio_one : paretoMeasure 1 1 (Iio 1) = 0 := by
  rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

/-- The standard Pareto tail: `P(v > s) = 1/s` for `s ≥ 1`. -/
private theorem pareto_Ioi {s : ℝ} (hs : 1 ≤ s) :
    paretoMeasure 1 1 (Ioi s) = ENNReal.ofReal (1 / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun x => ENNReal.ofReal (x ^ (-2 : ℝ)))
      (fun x (hx : s < x) => by
        rw [paretoPDF_of_le (by linarith)]; norm_num),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hs0)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
        Real.rpow_nonneg (le_of_lt (lt_trans hs0 hx)) _)),
    integral_Ioi_rpow_of_lt (by norm_num) hs0]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

local notation "μP" => fun _ : Fin 2 => paretoMeasure 1 1

/-- The standard Pareto law, not the shifted law with tail `1 / (1 + t)`: `P(v > 2) = 1/2`. -/
example : paretoMeasure 1 1 (Ioi 2) = ENNReal.ofReal (1 / 2) := pareto_Ioi (by norm_num)

/-- `P(t < second-highest value) = (1/t)²` for `t ≥ 1`: both values exceed `t`. -/
private theorem pareto_second {t : ℝ} (ht : 1 ≤ t) :
    Measure.pi μP {b | t < secondHighestBid b} = ENNReal.ofReal (1 / t) * ENNReal.ofReal (1 / t) :=
  by
  have hset : {b : Fin 2 → ℝ | t < secondHighestBid b} = univ.pi fun _ => Ioi t := by
    ext b
    simp only [mem_ofPred_eq, lt_secondHighestBid_iff (by linarith : (0 : ℝ) ≤ t), mem_pi,
      mem_univ, mem_Ioi, true_implies]
    constructor
    · rintro ⟨i, j, hij, hi, hj⟩ k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · intro h; exact ⟨0, 1, by decide, h 0, h 1⟩
  rw [hset, Measure.pi_pi, Fin.prod_univ_two]
  simp [pareto_Ioi ht]

/-- **The reserve `1` earns `2`** for two independent standard Pareto buyers: `1 · P(top ≥ 1) = 1`
plus `∫_{t>1} P(both values > t) dt = ∫_{t>1} t⁻² dt = 1`. -/
theorem pareto_reserve_one : anonymousReserveRevenue μP 1 = 2 := by
  rw [anonymousReserveRevenue_eq μP zero_le_one, pi_le_highestBid μP one_pos]
  have hprod : ∏ i : Fin 2, paretoMeasure 1 1 (Iio 1) = 0 := by simp [pareto_Iio_one]
  have hint : ∫⁻ t in Ioi (1 : ℝ), Measure.pi μP {b | t < secondHighestBid b} = 1 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (t ^ (-2 : ℝ)))
      (fun t (ht : 1 < t) => by
        rw [pareto_second ht.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_neg (by linarith), Real.rpow_two]
        field_simp),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
          Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _)),
      integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  rw [hprod, tsub_zero, mul_one, hint, ENNReal.ofReal_one]
  norm_num

/-- The receipt of the reserve `1` is integrable and its expectation is `2`. -/
example : Integrable (reserveReceipt (n := 2) 1) (Measure.pi μP) ∧
    ∫ b, reserveReceipt 1 b ∂Measure.pi μP = 2 := by
  have hnn : 0 ≤ᵐ[Measure.pi μP] reserveReceipt (n := 2) 1 :=
    Filter.Eventually.of_forall (reserveReceipt_nonneg zero_le_one)
  have hlin : ∫⁻ b, ENNReal.ofReal (reserveReceipt (n := 2) 1 b) ∂Measure.pi μP = 2 :=
    pareto_reserve_one
  have hI : Integrable (reserveReceipt (n := 2) 1) (Measure.pi μP) :=
    ⟨(measurable_reserveReceipt zero_le_one).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (by rw [hlin]; exact ENNReal.ofNat_lt_top)⟩
  refine ⟨hI, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hI hnn
  rw [hlin, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun b => reserveReceipt_nonneg zero_le_one b)
      (by norm_num)] at h
  exact h

/-- **Each value has infinite mean**: `∫ v d(paretoMeasure 1 1) = ∞`, by the layer-cake formula
and `∫_{t>1} t⁻¹ dt = ∞`. -/
example : ∫⁻ x, ENNReal.ofReal x ∂paretoMeasure 1 1 = ⊤ := by
  have hnn : 0 ≤ᵐ[paretoMeasure 1 1] fun x : ℝ => x := by
    have : paretoMeasure 1 1 {x | ¬ 0 ≤ x} = 0 :=
      measure_mono_null (fun x (hx : ¬ 0 ≤ x) => show x < 1 by linarith) pareto_Iio_one
    exact measure_eq_zero_iff_ae_notMem.mp this |>.mono fun x hx => by simpa using hx
  rw [lintegral_eq_lintegral_meas_lt _ hnn measurable_id.aemeasurable]
  refine eq_top_mono (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) ?_
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (t ^ (-1 : ℝ)))
    (fun t (ht : 1 < t) => by
      change paretoMeasure 1 1 {a : ℝ | t < a} = ENNReal.ofReal (t ^ (-1 : ℝ))
      rw [show {a : ℝ | t < a} = Ioi t from rfl, pareto_Ioi ht.le, Real.rpow_neg_one, one_div])]
  by_contra h
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun t : ℝ => t ^ (-1 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
      Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _)
  have hI : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) :=
    ⟨(continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (lt_trans one_pos hx))
      ).aestronglyMeasurable measurableSet_Ioi,
      (hasFiniteIntegral_iff_ofReal hnn').mpr (lt_top_iff_ne_top.mpr h)⟩
  exact absurd ((integrableOn_Ioi_rpow_iff one_pos).mp hI) (by norm_num)

/-! ### Axiom guards -/

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.ReceiptExamples.0.MathlibExtTest.GameTheory.MechanismDesign.ReceiptExamples.pareto_reserve_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pareto_reserve_one

end MathlibExtTest.GameTheory.MechanismDesign.ReceiptExamples
