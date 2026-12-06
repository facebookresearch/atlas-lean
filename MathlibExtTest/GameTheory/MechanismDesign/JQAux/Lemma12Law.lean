/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQAux.Lemma12Law
import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Lemma 12 for value laws: actual laws, boundaries and controls

The laws are point masses and the value laws `valueLaw (fun q => b + m q)` of affine revenue
curves (`RevenueCurveLaw`), whose raw curve is `b + m q` on `(0, 1]`, with right limit `b` at `0`
and raw value `0` at `0`.

* **Inhabited, no ordinary bidders.** The special buyer of curve `1 - q` (`r₀ = 1`): every
  hypothesis holds (the receipt at `p` is `p/(p + 1)`), and the theorem gives `1/√3 < 1`. This
  does not exercise the chord step.
* **A positive endpoint.** The special buyer at `0` (`r₀ = 0`) with an ordinary buyer of curve
  `1 + 2q` (endpoint `1`, chord slope `2 > 1`) meets every hypothesis except feasibility, so the
  theorem shows feasibility fails; directly, the receipt at `p = 3` is `3`.
* **Lemma 6 cannot be dropped.** The special buyer at `0` with an ordinary buyer of curve `1 - q`
  meets every other hypothesis (receipt `p/(p + 1) ≤ 1`, `0 + 1 = 1`); its chords have slope `-1`,
  and `1/√3 < 0` fails.
* **`r₀ + ∑ rᵢ(0+) = 1` cannot be dropped.** The special buyer at `0` alone is feasible (receipt
  `0`), and `1/√3 < 0` fails.
* **The endpoint is the right limit.** For the curve `1 + 2q` the raw value at `0` is `0`; with it
  the sum hypothesis would read `0 + 0 = 1`, false.
* **The chord step.** `limitAtZero_add_chord_mul_le` is tight on an affine curve; for
  `1 + 2q - q²` and the chord to `u = 1/2` it holds at `q = 1/4` and fails at `q = 1 > u`.
* **The tail step and ties.** At the point mass `3`, the price of quantile `1/2` is `3`; the left
  CDF at the tie `3` is `0 ≤ 1/2`, while the closed CDF there is `1`, and above the price, at `4`,
  the left CDF is `1`.
* **The independent receipt.** Point masses at `0` and `3` earn `3` at the price `3`, where the
  top value ties, and `0` at `4`.
* **A feasible instance with a positive ordinary endpoint.** The special buyer of curve
  `(9/10)(1 - q)` and an ordinary buyer of curve `min (1/10 + 2q) ((1/5)(1 - q))` meet every
  hypothesis: normalization `9/10 + 1/10 = 1` with the right limit, the chord `2 > 1 + 9/10` at
  `u = 1/44`, and receipt at most `1` at every price `p > 1`; the theorem gives `1/√3 < 9/10`.
  Controls: the raw value `0` at `0` breaks the normalization, the chord to `u = 1` has slope
  `-1/10`, and raising the cap to `min (1/10 + 2q) (1 - q)` makes the receipt at `p = 2` exceed `1`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQAux.Lemma12Law

open MeasureTheory Set Filter Topology Real
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQAux

/-! ### Affine revenue curves and their value laws -/

section Affine

variable {b m : ℝ}

private lemma affine_concave : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => b + m * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq (by
    simp only [smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring)⟩

private lemma affine_cont : ContinuousOn (fun q : ℝ => b + m * q) (Icc 0 1) :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousOn

private lemma sellQuantile_affine (hb : 0 ≤ b) (v : ℝ) :
    sellQuantile (fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  split_ifs with hv
  · have hs : sellSet (fun q => b + m * q) v = Icc 0 1 := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · exact fun h => h.1
      · intro hq
        refine ⟨hq, ?_⟩
        nlinarith [hq.1, hq.2]
    rw [sellQuantile, hs, csSup_Icc zero_le_one]
  · push Not at hv
    have hvm : 0 < v - m := by linarith
    have hs : sellSet (fun q => b + m * q) v = Icc 0 (b / (v - m)) := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨hq0, _⟩, h⟩
        exact ⟨hq0, by rw [le_div_iff₀ hvm]; linarith⟩
      · rintro ⟨hq0, h⟩
        have hb1 : b / (v - m) ≤ 1 := by rw [div_le_one hvm]; linarith
        have hq1 : q ≤ 1 := h.trans hb1
        rw [le_div_iff₀ hvm] at h
        exact ⟨⟨hq0, hq1⟩, by linarith⟩
    rw [sellQuantile, hs, csSup_Icc (div_nonneg hb hvm.le)]

private lemma acceptProb_affine (hb : 0 ≤ b) (v : ℝ) :
    acceptProb (valueLaw fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  rw [acceptProb, valueLaw_real_Ici affine_concave affine_cont (by simpa using hb),
    sellQuantile_affine hb]

private lemma real_Iio_affine (hb : 0 ≤ b) (v : ℝ) :
    (valueLaw fun q => b + m * q).real (Iio v) = 1 - if v ≤ b + m then 1 else b / (v - m) := by
  rw [valueLaw_real_Iio affine_concave affine_cont (by simpa using hb), sellQuantile_affine hb]

private lemma support_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    (valueLaw fun q => b + m * q) (Iio 0) = 0 := by
  have h := real_Iio_affine (m := m) hb 0
  simp only [hbm, ↓reduceIte, sub_self] at h
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h

private lemma quantilePrice_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : quantilePrice (valueLaw fun q => b + m * q) q = m + b / q := by
  have hq0 := hq.1
  have hbq : b ≤ b / q := by rw [le_div_iff₀ hq0]; nlinarith [hq.2]
  have hs : {v | q ≤ acceptProb (valueLaw fun q => b + m * q) v} = Iic (m + b / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_affine hb]
    split_ifs with hv
    · simp only [hq.2, true_iff]; linarith
    · push Not at hv
      have hvm : 0 < v - m := by linarith
      rw [le_div_iff₀ hvm]
      constructor
      · intro h
        rw [le_div_iff₀ hq0] at hbq
        have : v - m ≤ b / q := by rw [le_div_iff₀ hq0]; linarith
        linarith
      · intro h
        have : v - m ≤ b / q := by linarith
        rw [le_div_iff₀ hq0] at this
        linarith
  rw [quantilePrice, hs, csSup_Iic]

private lemma revenueCurve_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (valueLaw fun q => b + m * q) q = b + m * q := by
  rw [revenueCurve, quantilePrice_affine hb hq]
  field_simp [hq.1.ne']
  ring

private lemma isRegular_affine (hb : 0 ≤ b) :
    IsRegular (valueLaw fun q => b + m * q) :=
  (affine_concave.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
    fun _ hq => (revenueCurve_affine hb hq).symm

private lemma nonneg_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (valueLaw fun q => b + m * q) x := fun x hx => by
  rw [revenueCurve_affine hb hx]; nlinarith [hx.1, hx.2]

private lemma limitAtZero_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    limitAtZero (revenueCurve (valueLaw fun q => b + m * q)) = b := by
  have h1 := tendsto_limitAtZero (isRegular_affine hb) (nonneg_affine hb hbm)
  have h2 : Tendsto (fun q : ℝ => b + m * q) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun q : ℝ => b + m * q) (𝓝 0) (𝓝 (b + m * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  exact (revenueCurve_affine hb ⟨hq.1, hq.2.le⟩).symm

end Affine

/-- The ordinary buyer of curve `1 + 2q`. -/
private noncomputable abbrev up : Measure ℝ := valueLaw fun q => 1 + 2 * q
/-- The equal-revenue buyer of curve `1 - q`. -/
private noncomputable abbrev er : Measure ℝ := valueLaw fun q => 1 + (-1) * q

private lemma real_Iio_er {p : ℝ} (hp : 0 < p) : er.real (Iio p) = p / (p + 1) := by
  rw [real_Iio_affine zero_le_one]
  simp only [show ¬ p ≤ 1 + -1 by linarith, ↓reduceIte, sub_neg_eq_add]
  have : p + 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Inhabited, no ordinary bidders -/

private noncomputable abbrev lawsOne : Fin 1 → Measure ℝ := fun _ => er

example : 1 / √3 < (1 : ℝ) := by
  refine inv_sqrt_three_lt_of_receipt_le_one lawsOne zero_le_one (fun p hp => real_Iio_er hp)
    (fun i => i.elim0) (fun i => i.elim0) (by simp) (fun i => i.elim0) fun p hp => ?_
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, real_Iio_er (by linarith)]
  rw [show p * (1 - p / (p + 1)) = p / (p + 1) by field_simp; ring, div_le_one (by linarith)]
  linarith

/-! ### A positive endpoint: the hypotheses force infeasibility -/

private noncomputable def lawsUp : Fin 2 → Measure ℝ := Fin.cons (Measure.dirac 0) fun _ => up

private instance : ∀ i, IsProbabilityMeasure (lawsUp i) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [lawsUp, Fin.cons_zero, Fin.cons_succ] <;>
    infer_instance

private lemma real_Iio_dirac_zero {p : ℝ} (hp : 0 < p) :
    (Measure.dirac (0 : ℝ)).real (Iio p) = p / (p + 0) := by
  simp [measureReal_def, hp, hp.ne']

-- The ordinary buyer: support `[3, ∞)`, raw curve `1 + 2q`, endpoint `1`, raw value `0` at `0`.
example : revenueCurve up (1 / 2) = 2 := by
  rw [revenueCurve_affine zero_le_one ⟨by norm_num, by norm_num⟩]; norm_num
example : limitAtZero (revenueCurve up) = 1 := limitAtZero_affine zero_le_one (by norm_num)
example : revenueCurve up 0 = 0 := by simp [revenueCurve]

-- Using the raw value at `0` instead of the right limit breaks the sum hypothesis.
example : (0 : ℝ) + revenueCurve up 0 ≠ 1 := by simp [revenueCurve]

/-- Every hypothesis of Lemma 12 except feasibility holds, so feasibility fails. -/
example : ¬ ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi lawsUp ≤ 1 := by
  intro hfeas
  have hL : limitAtZero (revenueCurve up) = 1 := limitAtZero_affine zero_le_one (by norm_num)
  have h := inv_sqrt_three_lt_of_receipt_le_one (n := 1) lawsUp le_rfl
    (fun p hp => real_Iio_dirac_zero hp)
    (fun i => by fin_cases i; exact support_affine zero_le_one (by norm_num))
    (fun i => by fin_cases i; exact isRegular_affine zero_le_one)
    (by
      simp only [Fin.sum_univ_one]
      change 0 + limitAtZero (revenueCurve up) = 1
      rw [hL]; norm_num)
    (fun i _ => by
      fin_cases i
      refine ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩
      change 1 + 0 < (revenueCurve up 1 - limitAtZero (revenueCurve up)) / 1
      rw [hL, revenueCurve_affine zero_le_one ⟨one_pos, le_rfl⟩]
      norm_num)
    hfeas
  have : (0 : ℝ) < 1 / √3 := by positivity
  linarith

-- Directly: the ordinary buyer's value is at least `3` (the left CDF at `3` is `0`), so the
-- receipt at the price `3` is `3`.
example : ∫ v, anonymousReceipt 3 v ∂Measure.pi lawsUp = 3 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [lawsUp, Fin.cons_zero, Fin.cons_succ]
  rw [real_Iio_affine zero_le_one]
  norm_num

/-! ### Lemma 6 cannot be dropped -/

private noncomputable def lawsEr : Fin 2 → Measure ℝ := Fin.cons (Measure.dirac 0) fun _ => er

private instance : ∀ i, IsProbabilityMeasure (lawsEr i) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [lawsEr, Fin.cons_zero, Fin.cons_succ] <;>
    infer_instance

example : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi lawsEr ≤ 1 := by
  intro p hp
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [lawsEr, Fin.cons_zero, Fin.cons_succ]
  rw [real_Iio_dirac_zero (by linarith), real_Iio_er (by linarith), add_zero,
    div_self (by linarith), one_mul,
    show p * (1 - p / (p + 1)) = p / (p + 1) by field_simp; ring, div_le_one (by linarith)]
  linarith

example : (0 : ℝ) + limitAtZero (revenueCurve er) = 1 := by
  rw [limitAtZero_affine zero_le_one (by norm_num)]; norm_num

-- The chord property fails: every chord from the endpoint has slope `-1`.
example :
    ¬ ∃ u ∈ Ioc (0 : ℝ) 1, 1 + 0 < (revenueCurve er u - limitAtZero (revenueCurve er)) / u := by
  rintro ⟨u, hu, h⟩
  rw [limitAtZero_affine zero_le_one (by norm_num), revenueCurve_affine zero_le_one hu,
    show (1 + -1 * u - 1) / u = -1 by field_simp [hu.1.ne']; ring] at h
  norm_num at h

example : ¬ (1 / √3 < (0 : ℝ)) := by
  have : (0 : ℝ) < 1 / √3 := by positivity
  linarith

/-! ### `r₀ + ∑ rᵢ(0+) = 1` cannot be dropped -/

private noncomputable abbrev lawsZero : Fin 1 → Measure ℝ := fun _ => Measure.dirac 0

example : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi lawsZero ≤ 1 := by
  intro p hp
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, real_Iio_dirac_zero (by linarith),
    add_zero, div_self (by linarith)]
  norm_num

example : (0 : ℝ) + ∑ i : Fin 0, limitAtZero (revenueCurve (lawsZero i.succ)) ≠ 1 := by simp

/-! ### The chord step -/

-- Tight on an affine curve: the chord from `(0, 1)` to `(1, 3)` is the curve.
example : limitAtZero (revenueCurve up) + (revenueCurve up 1 - limitAtZero (revenueCurve up)) / 1 *
    (1 / 2) ≤ revenueCurve up (1 / 2) :=
  limitAtZero_add_chord_mul_le (isRegular_affine zero_le_one)
    (nonneg_affine zero_le_one (by norm_num)) ⟨one_pos, le_rfl⟩ ⟨by norm_num, by norm_num⟩

private lemma curv_concave : ConcaveOn ℝ (Ioc (0 : ℝ) 1) (fun q : ℝ => 1 + 2 * q - q ^ 2) := by
  have h : ConcaveOn ℝ univ (fun q : ℝ => 1 + 2 * q - q ^ 2) := by
    have hc : ConvexOn ℝ univ (fun q : ℝ => q ^ 2) := even_two.convexOn_pow
    have hl : ConcaveOn ℝ univ (fun q : ℝ => 1 + 2 * q) :=
      ⟨convex_univ, fun x _ y _ s t _ _ hst => le_of_eq (by
        simp only [smul_eq_mul]; have : t = 1 - s := by linarith
        subst this; ring)⟩
    exact hl.sub hc
  exact h.subset (subset_univ _) (convex_Ioc 0 1)

private lemma curv_limit : limitAtZero (fun q : ℝ => 1 + 2 * q - q ^ 2) = 1 := by
  have h1 := tendsto_limitAtZero curv_concave (fun x hx => by nlinarith [hx.1, hx.2])
  have h2 : Tendsto (fun q : ℝ => 1 + 2 * q - q ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun q : ℝ => 1 + 2 * q - q ^ 2) (𝓝 0) (𝓝 (1 + 2 * 0 - 0 ^ 2)) :=
      (by fun_prop : Continuous fun q : ℝ => 1 + 2 * q - q ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1 h2

-- On the strictly concave curve `1 + 2q - q²`, the chord to `u = 1/2` has slope `3/2`: it lies
-- below the curve at `q = 1/4` and above it at `q = 1 > u`.
example : (1 : ℝ) + (7 / 4 - 1) / (1 / 2) * (1 / 4) ≤ 1 + 2 * (1 / 4) - (1 / 4) ^ 2 := by
  have h := limitAtZero_add_chord_mul_le curv_concave (fun x hx => by nlinarith [hx.1, hx.2])
    (u := 1 / 2) (q := 1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  rw [curv_limit] at h
  norm_num at h ⊢
example : ¬ ((1 : ℝ) + (7 / 4 - 1) / (1 / 2) * 1 ≤ 1 + 2 * 1 - 1 ^ 2) := by norm_num

/-! ### The tail step at a tie -/

example : quantilePrice (Measure.dirac (3 : ℝ)) (1 / 2) = 3 :=
  quantilePrice_dirac ⟨by norm_num, by norm_num⟩
-- At the tie the value is not below the price: the left CDF is `0 ≤ 1 - 1/2`.
example : (Measure.dirac (3 : ℝ)).real (Iio 3) ≤ 1 - 1 / 2 := by
  norm_num [measureReal_def]
-- The closed CDF at the tie is `1`, above `1 - 1/2`.
example : ¬ (Measure.dirac (3 : ℝ)).real (Iic 3) ≤ 1 - 1 / 2 := by
  norm_num [measureReal_def]
-- Above the price of the quantile, at `4`, the left CDF is `1`.
example : ¬ (Measure.dirac (3 : ℝ)).real (Iio 4) ≤ 1 - 1 / 2 := by
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]

/-! ### The independent receipt -/

private noncomputable def lawsPts : Fin 2 → Measure ℝ :=
  Fin.cons (Measure.dirac 0) fun _ => Measure.dirac 3

private instance : ∀ i, IsProbabilityMeasure (lawsPts i) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [lawsPts, Fin.cons_zero, Fin.cons_succ] <;>
    infer_instance

example : ∫ v, anonymousReceipt 3 v ∂Measure.pi lawsPts = 3 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [lawsPts, Fin.cons_zero, Fin.cons_succ]
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]
example : ∫ v, anonymousReceipt 4 v ∂Measure.pi lawsPts = 0 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [lawsPts, Fin.cons_zero, Fin.cons_succ]
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]

/-! ### A feasible instance with a positive ordinary endpoint

The special buyer has the curve `(9/10)(1 - q)`, so `r₀ = 9/10` and its left CDF is
`p / (p + 9/10)`. The ordinary buyer has the value law of `r(q) = min (1/10 + 2q) ((1/5)(1 - q))`:
its raw curve is `r` on `(0, 1]`, its right limit at `0` is `1/10` (the raw value at `0` is `0`),
and its chord from the endpoint to `u = 1/44` has slope `2 > 1 + 9/10`. Its selling quantile
`s(p)` (the probability that its value is at least `p`) is at most `(1/5)/(p + 1/5)`, and at most
`(1/10)/(p - 2)` for `p > 2`. With the special buyer's left CDF, the receipt at `p` is at most `1`
exactly when `s(p) ≤ (1/10)/p + (9/10)/p²`; the first bound gives this for `1 < p ≤ 3` and the
second for `p ≥ 3`. So every hypothesis of `inv_sqrt_three_lt_of_receipt_le_one` holds, with a
positive ordinary endpoint, a strict chord and feasibility at every `p > 1`. -/

section Curve

variable {r : ℝ → ℝ}

private lemma quantilePrice_valueLaw (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : quantilePrice (valueLaw r) q = r q / q := by
  have hs : {v | q ≤ acceptProb (valueLaw r) v} = Iic (r q / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb, valueLaw_real_Ici hr hc h0, le_div_iff₀ hq.1]
    constructor
    · intro h
      exact (mem_sellSet_of_le hr h0 (sellQuantile_mem hc h0 v) hq.1 h).2
    · intro h
      exact le_csSup (bddAbove_sellSet v) ⟨⟨hq.1.le, hq.2⟩, h⟩
  rw [quantilePrice, hs, csSup_Iic]

private lemma revenueCurve_valueLaw (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (valueLaw r) q = r q := by
  rw [revenueCurve, quantilePrice_valueLaw hr hc h0 hq, mul_div_cancel₀ _ hq.1.ne']

private lemma limitAtZero_valueLaw (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (hnn : ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ r q) :
    limitAtZero (revenueCurve (valueLaw r)) = r 0 := by
  have hreg : IsRegular (valueLaw r) :=
    (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
      fun _ hq => (revenueCurve_valueLaw hr hc h0 hq).symm
  have h1 := tendsto_limitAtZero hreg fun x hx => by
    rw [revenueCurve_valueLaw hr hc h0 hx]; exact hnn x ⟨hx.1.le, hx.2⟩
  have hm : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have h2 : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) :=
    ((hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hm).tendsto
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  exact (revenueCurve_valueLaw hr hc h0 ⟨hq.1, hq.2.le⟩).symm

end Curve

/-- The ordinary buyer's curve `min (1/10 + 2q) ((1/5)(1 - q))`, a kink at `q = 1/22`. -/
private noncomputable def kink (c : ℝ) : ℝ → ℝ := fun q => min (1 / 10 + 2 * q) (c * (1 - q))

private lemma kink_concave (c : ℝ) : ConcaveOn ℝ (Icc 0 1) (kink c) := by
  have hA : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => 1 / 10 + 2 * q) :=
    ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq (by
      simp only [smul_eq_mul]; have : t = 1 - s := by linarith
      subst this; ring)⟩
  have hB : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => c * (1 - q)) :=
    ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq (by
      simp only [smul_eq_mul]; have : t = 1 - s := by linarith
      subst this; ring)⟩
  exact hA.inf hB

private lemma kink_cont (c : ℝ) : ContinuousOn (kink c) (Icc 0 1) :=
  ((continuous_const.add (continuous_const.mul continuous_id)).min
    (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn

private lemma kink_zero {c : ℝ} (hc : 1 / 10 ≤ c) : kink c 0 = 1 / 10 := by
  simp only [kink, mul_zero, add_zero, sub_zero, mul_one]
  exact min_eq_left hc

private lemma kink_nonneg {c : ℝ} (hc : 0 ≤ c) : ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ kink c q :=
  fun q hq => le_min (by linarith [hq.1]) (mul_nonneg hc (by linarith [hq.2]))

/-- The ordinary buyer. -/
private noncomputable abbrev ord : Measure ℝ := valueLaw (kink (1 / 5))
/-- The special buyer, `r₀ = 9/10`. -/
private noncomputable abbrev spec : Measure ℝ := valueLaw fun q => 9 / 10 + (-9 / 10) * q

private noncomputable def lawsKink : Fin 2 → Measure ℝ := Fin.cons spec fun _ => ord

private instance : ∀ i, IsProbabilityMeasure (lawsKink i) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [lawsKink, Fin.cons_zero, Fin.cons_succ] <;>
    infer_instance

private lemma real_Iio_spec {p : ℝ} (hp : 0 < p) : spec.real (Iio p) = p / (p + 9 / 10) := by
  rw [real_Iio_affine (by norm_num)]
  simp only [show ¬ p ≤ 9 / 10 + -9 / 10 by linarith, ↓reduceIte]
  rw [show p - -9 / 10 = p + 9 / 10 by ring]
  have : p + 9 / 10 ≠ 0 := by linarith
  field_simp
  ring

private lemma kink_h0 : (0 : ℝ) ≤ kink (1 / 5) 0 := by rw [kink_zero (by norm_num)]; norm_num

-- The two upper bounds on the ordinary buyer's selling quantile.
private lemma sell_le_cap {p : ℝ} (hp : 0 < p) :
    sellQuantile (kink (1 / 5)) p ≤ (1 / 5) / (p + 1 / 5) :=
  csSup_le ⟨0, zero_mem_sellSet kink_h0 p⟩ fun q hq => by
    rw [le_div_iff₀ (by linarith)]
    have := hq.2.trans (min_le_right _ _)
    linarith

private lemma sell_le_tail {p : ℝ} (hp : 2 < p) :
    sellQuantile (kink (1 / 5)) p ≤ (1 / 10) / (p - 2) :=
  csSup_le ⟨0, zero_mem_sellSet kink_h0 p⟩ fun q hq => by
    rw [le_div_iff₀ (by linarith)]
    have := hq.2.trans (min_le_left _ _)
    linarith

/-- The ordinary buyer's selling quantile meets `s(p) ≤ (1/10)/p + (9/10)/p²` at every `p > 1`. -/
private lemma sell_le {p : ℝ} (hp : 1 < p) :
    p ^ 2 * sellQuantile (kink (1 / 5)) p ≤ p / 10 + 9 / 10 := by
  set s := sellQuantile (kink (1 / 5)) p
  have hs0 : 0 ≤ s := le_csSup (bddAbove_sellSet p) (zero_mem_sellSet kink_h0 p) |>.trans' le_rfl
  rcases le_or_gt p 3 with h3 | h3
  · have h := sell_le_cap (by linarith : 0 < p)
    rw [le_div_iff₀ (by linarith)] at h
    -- `s p ≤ 1/5`, so `p² s ≤ p/5 ≤ p/10 + 9/10` for `p ≤ 9`
    nlinarith
  · have h := sell_le_tail (by linarith : 2 < p)
    rw [le_div_iff₀ (by linarith)] at h
    nlinarith

-- The ordinary buyer: raw curve `kink` on `(0, 1]`, right limit `1/10`, raw value `0` at `0`.
private lemma limitAtZero_ord : limitAtZero (revenueCurve ord) = 1 / 10 := by
  rw [limitAtZero_valueLaw (kink_concave _) (kink_cont _) kink_h0 (kink_nonneg (by norm_num)),
    kink_zero (by norm_num)]
example : revenueCurve ord 0 = 0 := by simp [revenueCurve]
example : revenueCurve ord (1 / 44) = 8 / 55 := by
  rw [revenueCurve_valueLaw (kink_concave _) (kink_cont _) kink_h0 ⟨by norm_num, by norm_num⟩]
  norm_num [kink]

/-- Every hypothesis of `inv_sqrt_three_lt_of_receipt_le_one` holds for `lawsKink`. -/
example : 1 / √3 < (9 / 10 : ℝ) :=
  inv_sqrt_three_lt_of_receipt_le_one lawsKink (r₀ := 9 / 10) (by norm_num)
    -- the special buyer's left CDF
    (fun p hp => real_Iio_spec hp)
    -- the ordinary buyer's law lives on `[0, ∞)`
    (fun i => by
      fin_cases i
      change ord (Iio 0) = 0
      have h := valueLaw_real_Iio (kink_concave (1 / 5)) (kink_cont _) kink_h0 0
      have hs : sellQuantile (kink (1 / 5)) 0 = 1 :=
        le_antisymm (csSup_le ⟨0, zero_mem_sellSet kink_h0 0⟩ fun q hq => hq.1.2)
          (le_csSup (bddAbove_sellSet 0) ⟨⟨zero_le_one, le_rfl⟩, by
            simpa using kink_nonneg (c := 1 / 5) (by norm_num) 1 ⟨zero_le_one, le_rfl⟩⟩)
      rw [hs, sub_self, measureReal_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top _ _)] at h
      exact h)
    -- raw regularity: concave on `(0, 1]`
    (fun i => by
      fin_cases i
      exact ((kink_concave _).subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
        fun _ hq => (revenueCurve_valueLaw (kink_concave _) (kink_cont _) kink_h0 hq).symm)
    -- normalization with the right limit: `9/10 + 1/10 = 1`
    (by
      simp only [Fin.sum_univ_one]
      change 9 / 10 + limitAtZero (revenueCurve ord) = 1
      rw [limitAtZero_ord]; norm_num)
    -- Lemma 6 in chord form, at `u = 1/44`: slope `2 > 1 + 9/10`
    (fun i _ => by
      fin_cases i
      refine ⟨1 / 44, ⟨by norm_num, by norm_num⟩, ?_⟩
      change 1 + 9 / 10 < (revenueCurve ord (1 / 44) - limitAtZero (revenueCurve ord)) / (1 / 44)
      rw [limitAtZero_ord,
        revenueCurve_valueLaw (kink_concave _) (kink_cont _) kink_h0 ⟨by norm_num, by norm_num⟩]
      norm_num [kink])
    -- feasibility at every `p > 1`, with the independent receipt
    (fun p hp => by
      rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ, Fin.prod_univ_one]
      simp only [lawsKink, Fin.cons_zero, Fin.cons_succ]
      rw [real_Iio_spec (by linarith),
        valueLaw_real_Iio (kink_concave _) (kink_cont _) kink_h0]
      have hD : 0 < p + 9 / 10 := by linarith
      have key := sell_le hp
      rw [show p * (1 - p / (p + 9 / 10) * (1 - sellQuantile (kink (1 / 5)) p)) =
          (p * (p + 9 / 10) - p ^ 2 * (1 - sellQuantile (kink (1 / 5)) p)) / (p + 9 / 10) by
        field_simp, div_le_one hD]
      nlinarith)

-- Using the raw value at `0` instead of the right limit breaks the normalization.
example : (9 / 10 : ℝ) + revenueCurve ord 0 ≠ 1 := by simp [revenueCurve]; norm_num

-- The chord to `u = 1` has slope `-1/10`: the chord witness must be near `0`.
example : ¬ (1 + 9 / 10 : ℝ) < (revenueCurve ord 1 - limitAtZero (revenueCurve ord)) / 1 := by
  rw [limitAtZero_ord, revenueCurve_valueLaw (kink_concave _) (kink_cont _) kink_h0
    ⟨one_pos, le_rfl⟩]
  norm_num [kink]

-- Raising the cap to `c = 1` breaks feasibility: with the same special buyer, quantile `1/3`
-- sells at the price `2`, and the receipt there exceeds `1`.
private noncomputable def lawsCap : Fin 2 → Measure ℝ :=
  Fin.cons spec fun _ => valueLaw (kink 1)

private instance : ∀ i, IsProbabilityMeasure (lawsCap i) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [lawsCap, Fin.cons_zero, Fin.cons_succ] <;>
    infer_instance

example : 1 < ∫ v, anonymousReceipt 2 v ∂Measure.pi lawsCap := by
  have h0 : (0 : ℝ) ≤ kink 1 0 := by rw [kink_zero (by norm_num)]; norm_num
  have hs : 1 / 3 ≤ sellQuantile (kink 1) 2 :=
    le_csSup (bddAbove_sellSet 2) ⟨⟨by norm_num, by norm_num⟩, by norm_num [kink]⟩
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [lawsCap, Fin.cons_zero, Fin.cons_succ]
  rw [real_Iio_spec (by norm_num), valueLaw_real_Iio (kink_concave _) (kink_cont _) h0]
  nlinarith

-- The positive-price formula at scale zero does not identify the buyer's law below zero.
example (p : ℝ) (hp : 0 < p) : (Measure.dirac (-1 : ℝ)).real (Iio p) = p / (p + 0) := by
  have hm : (-1 : ℝ) ∈ Iio p := by change -1 < p; linarith
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, hm, hp.ne']

example : (Measure.dirac (-1 : ℝ)).real (Iio 0) = 1 ∧
    (Measure.dirac (0 : ℝ)).real (Iio 0) = 0 := by
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQAux.inv_sqrt_three_lt_of_receipt_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_sqrt_three_lt_of_receipt_le_one

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQAux.limitAtZero_add_chord_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitAtZero_add_chord_mul_le

end MathlibExtTest.GameTheory.MechanismDesign.JQAux.Lemma12Law
