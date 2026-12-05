/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingQuarter
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tests for the threshold/chord anonymous-pricing bound.

Each block checks a mathematical claim on a concrete law, independently of the proof of the
headline: point masses (regular, linear curve), the uniform law on `[0, 1]` (regular,
`R q = q * (1 - q)`), an irregular two-atom law (both the chord bound and the price-`E / 2`
conclusion fail, so regularity cannot be dropped), the endpoint `q = 1` where the lower
quantile convention differs, heterogeneous non-identical bidders with an irrational
threshold, zero revenue, and sign controls showing that the finite threshold and product steps
need their price to be nonnegative, respectively positive. -/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing

/-! ### Point masses -/

theorem acceptProb_dirac (a p : ℝ) :
    acceptProb (Measure.dirac a) p = if p ≤ a then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ a <;> simp [h, Set.indicator]

theorem dirac_Iio_zero {a : ℝ} (ha : 0 ≤ a) : Measure.dirac a (Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp [Set.indicator, not_lt.2 ha]

theorem quantilePrice_dirac (a : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice (Measure.dirac a) q = a := by
  have hset : {v | q ≤ acceptProb (Measure.dirac a) v} = Iic a := by
    ext v
    change q ≤ acceptProb (Measure.dirac a) v ↔ v ≤ a
    rw [acceptProb_dirac]
    by_cases h : v ≤ a
    · simp [h, hq1]
    · simp only [h, iff_false, ite_false, not_le]
      exact hq0
  rw [quantilePrice, hset, csSup_Iic]

theorem isRegular_dirac (a : ℝ) : IsRegular (Measure.dirac a) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  have hz : s * x + t * y ∈ Ioc (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using convex_Ioc (0 : ℝ) 1 hx hy hs ht hst
  simp only [revenueCurve, smul_eq_mul, quantilePrice_dirac a hx.1 hx.2,
    quantilePrice_dirac a hy.1 hy.2, quantilePrice_dirac a hz.1 hz.2]
  exact le_of_eq (by ring)

/-- Endpoint convention: at `q = 1` the price of a point mass at `a` is `a` (the price sells
for sure), while the lower quantile `cdfQuantile` is `0` by its convention outside `(0, 1)`.
The two are different functions, so reusing `cdfQuantile` here would understate `R 1`. -/
example : quantilePrice (Measure.dirac (3 : ℝ)) 1 = 3 ∧
    ProbabilityTheory.cdfQuantile (Measure.dirac (3 : ℝ)) (1 - 1) = 0 := by
  refine ⟨quantilePrice_dirac 3 one_pos le_rfl, ?_⟩
  simp [ProbabilityTheory.cdfQuantile]

/-! ### The uniform law on `[0, 1]` -/

noncomputable abbrev unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif :=
  ⟨by simp [Real.volume_Icc]⟩

theorem acceptProb_unif_of_mem {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    acceptProb unif v = 1 - v := by
  unfold acceptProb
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ici]
  have : Ici v ∩ Icc (0 : ℝ) 1 = Icc v 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hv0.trans h1, h2⟩
  rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

theorem acceptProb_unif_of_one_lt {v : ℝ} (hv : 1 < v) : acceptProb unif v = 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ici]
  have : Ici v ∩ Icc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _ h3
    linarith
  simp [this]

theorem unif_Iio_zero : unif (Iio 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio (0 : ℝ) ∩ Icc 0 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  simp [this]

theorem quantilePrice_unif {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice unif q = 1 - q := by
  have hset : {v | q ≤ acceptProb unif v} = Iic (1 - q) := by
    ext v
    change q ≤ acceptProb unif v ↔ v ≤ 1 - q
    constructor
    · intro h
      by_contra hv
      push Not at hv
      rcases le_or_gt v 1 with hv1 | hv1
      · rw [acceptProb_unif_of_mem (by linarith) hv1] at h
        linarith
      · rw [acceptProb_unif_of_one_lt hv1] at h
        linarith
    · intro hv
      rcases le_or_gt 0 v with hv0 | hv0
      · rw [acceptProb_unif_of_mem hv0 (by linarith)]
        linarith
      · have h1 : acceptProb unif 0 ≤ acceptProb unif v := acceptProb_antitone hv0.le
        rw [acceptProb_unif_of_mem le_rfl zero_le_one] at h1
        linarith
  rw [quantilePrice, hset, csSup_Iic]

theorem revenueCurve_unif {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    revenueCurve unif q = q * (1 - q) := by
  rw [revenueCurve, quantilePrice_unif hq0 hq1]

theorem isRegular_unif : IsRegular unif := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  have hz := convex_Ioc (0 : ℝ) 1 hx hy hs ht hst
  simp only [smul_eq_mul] at hz ⊢
  rw [revenueCurve_unif hx.1 hx.2, revenueCurve_unif hy.1 hy.2, revenueCurve_unif hz.1 hz.2]
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]

/-- Two uniform bidders: the ex ante objective at `q = (1/2, 1/2)` is `1/2`, and the
threshold price `1/4` earns `1/4 * (1 - (1/4)^2) = 15/64 ≥ 1/8`, matching the headline. -/
example :
    exAnteObjective (fun _ : Fin 2 => unif) (fun _ => 1 / 2) = 1 / 2 ∧
    (1 / 4 : ℝ) * (1 - ∏ _i : Fin 2, unif.real (Iio (1 / 4))) = 15 / 64 := by
  have hI : unif.real (Iio (1 / 4 : ℝ)) = 1 / 4 := by
    rw [real_Iio_eq_one_sub_acceptProb, acceptProb_unif_of_mem (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · simp only [exAnteObjective, revenueCurve_unif (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [hI]
    norm_num

example : (1 / 2 : ℝ) / 4 ≤ (1 / 2) / 2 * (1 - ∏ _i : Fin 2, unif.real (Iio ((1 / 2) / 2))) := by
  have h := quarter_exAnteObjective_le_anonymousPrice (fun _ : Fin 2 => unif)
    (fun _ => unif_Iio_zero) (fun _ => isRegular_unif) (q := fun _ => 1 / 2)
    (fun _ => by norm_num) (by simp)
  have hE : exAnteObjective (fun _ : Fin 2 => unif) (fun _ => 1 / 2) = 1 / 2 := by
    simp only [exAnteObjective, revenueCurve_unif (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hE] at h
  exact h (by norm_num)

/-! ### Heterogeneous bidders and an irrational threshold -/

/-- Bidder `0` has value `√2` for sure; bidder `1` is uniform on `[0, 1]`. -/
noncomputable def hetero : Fin 2 → Measure ℝ := ![Measure.dirac (Real.sqrt 2), unif]

instance (i : Fin 2) : IsProbabilityMeasure (hetero i) := by
  fin_cases i <;> simp [hetero] <;> infer_instance

theorem hetero_Iio_zero (i : Fin 2) : hetero i (Iio 0) = 0 := by
  fin_cases i
  · exact dirac_Iio_zero (Real.sqrt_nonneg 2)
  · exact unif_Iio_zero

theorem hetero_isRegular (i : Fin 2) : IsRegular (hetero i) := by
  fin_cases i
  · exact isRegular_dirac _
  · exact isRegular_unif

theorem exAnteObjective_hetero :
    exAnteObjective hetero ![1 / 2, 1 / 2] = Real.sqrt 2 / 2 + 1 / 4 := by
  simp only [exAnteObjective, Fin.sum_univ_two]
  simp only [hetero, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [revenueCurve, quantilePrice_dirac _ (by norm_num) (by norm_num),
    revenueCurve_unif (by norm_num) (by norm_num)]
  ring

/-- The headline applied to non-identical laws, an atom and a continuous law, with the
irrational threshold `p = √2 / 4 + 1 / 8`. -/
theorem hetero_headline :
    (Real.sqrt 2 / 2 + 1 / 4) / 4 ≤ (Real.sqrt 2 / 2 + 1 / 4) / 2 *
      (1 - ∏ i, (hetero i).real (Iio ((Real.sqrt 2 / 2 + 1 / 4) / 2))) := by
  have h := quarter_exAnteObjective_le_anonymousPrice hetero hetero_Iio_zero hetero_isRegular
    (q := ![1 / 2, 1 / 2]) (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
  rw [exAnteObjective_hetero] at h
  exact h (by positivity)

/-- Independent check of the same instance: at the threshold the point-mass bidder accepts
for sure (`√2 / 4 + 1 / 8 < √2`), so the strict-refusal product is `0` and the revenue is the
threshold itself, twice the guaranteed `E / 4`. -/
example : ∏ i, (hetero i).real (Iio ((Real.sqrt 2 / 2 + 1 / 4) / 2)) = 0 := by
  rw [Fin.prod_univ_two]
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : (hetero 0).real (Iio ((Real.sqrt 2 / 2 + 1 / 4) / 2)) = 0 := by
    rw [real_Iio_eq_one_sub_acceptProb]
    simp only [hetero, Matrix.cons_val_zero]
    rw [acceptProb_dirac]
    split_ifs with h
    · norm_num
    · exact absurd (by linarith) h
  rw [h0, zero_mul]

/-! ### An irregular law: two atoms -/

/-- Value `0` with probability `3/4` and `4` with probability `1/4`. -/
noncomputable def twoAtom : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 4

instance : IsProbabilityMeasure twoAtom := ⟨by
  rw [twoAtom, add_apply, smul_apply, smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem twoAtom_apply {s : Set ℝ} (hs : MeasurableSet s) :
    twoAtom s = ENNReal.ofReal (3 / 4) * s.indicator 1 0 +
      ENNReal.ofReal (1 / 4) * s.indicator 1 4 := by
  rw [twoAtom, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

theorem twoAtom_Iio_zero : twoAtom (Iio 0) = 0 := by
  rw [twoAtom_apply measurableSet_Iio]
  simp [Set.indicator, show ¬ ((4 : ℝ) < 0) by norm_num]

theorem acceptProb_twoAtom (p : ℝ) :
    acceptProb twoAtom p = (if p ≤ 0 then 3 / 4 else 0) + (if p ≤ 4 then 1 / 4 else 0) := by
  rw [acceptProb, measureReal_def, twoAtom_apply measurableSet_Ici]
  by_cases h0 : p ≤ 0 <;> by_cases h4 : p ≤ 4
  · simp only [Set.indicator, mem_Ici, h0, h4, ite_true, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  · exact absurd (h0.trans (by norm_num)) h4
  · simp only [Set.indicator, mem_Ici, h0, h4, ite_true, ite_false, Pi.one_apply, mul_one,
      mul_zero, zero_add]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  · simp [Set.indicator, h0, h4]

theorem quantilePrice_twoAtom_quarter : quantilePrice twoAtom (1 / 4) = 4 := by
  have hset : {v | (1 / 4 : ℝ) ≤ acceptProb twoAtom v} = Iic 4 := by
    ext v
    change (1 / 4 : ℝ) ≤ acceptProb twoAtom v ↔ v ≤ 4
    rw [acceptProb_twoAtom]
    split_ifs with h0 h4 h4 <;> constructor <;> intro h <;> linarith
  rw [quantilePrice, hset, csSup_Iic]

theorem quantilePrice_twoAtom_half : quantilePrice twoAtom (1 / 2) = 0 := by
  have hset : {v | (1 / 2 : ℝ) ≤ acceptProb twoAtom v} = Iic 0 := by
    ext v
    change (1 / 2 : ℝ) ≤ acceptProb twoAtom v ↔ v ≤ 0
    rw [acceptProb_twoAtom]
    split_ifs with h0 h4 h4 <;> constructor <;> intro h <;> linarith
  rw [quantilePrice, hset, csSup_Iic]

theorem quantilePrice_twoAtom_one : quantilePrice twoAtom 1 = 0 := by
  have hset : {v | (1 : ℝ) ≤ acceptProb twoAtom v} = Iic 0 := by
    ext v
    change (1 : ℝ) ≤ acceptProb twoAtom v ↔ v ≤ 0
    rw [acceptProb_twoAtom]
    split_ifs with h0 h4 h4 <;> constructor <;> intro h <;> linarith
  rw [quantilePrice, hset, csSup_Iic]

/-- The two-atom law is not regular: `R (1/4) = 1` and `R 1 = 0`, but `R (1/2) = 0`, below
the chord value `2/3` at `1/2 = (2/3) * (1/4) + (1/3) * 1`. -/
theorem not_isRegular_twoAtom : ¬ IsRegular twoAtom := by
  intro h
  have hc := h.2 (show (1 / 4 : ℝ) ∈ Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  have hpt : (2 / 3 : ℝ) • (1 / 4 : ℝ) + (1 / 3 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [hpt] at hc
  simp only [revenueCurve, smul_eq_mul, quantilePrice_twoAtom_quarter,
    quantilePrice_twoAtom_half, quantilePrice_twoAtom_one] at hc
  norm_num at hc

/-- Without regularity the chord bound fails: at `q = 1/4` and `p = 1/2`, acceptance is `1/4`,
`R q * (1 - t) = 3/4` but `(1 - q) * p * t = 3/32`. -/
example : ¬ (revenueCurve twoAtom (1 / 4) * (1 - acceptProb twoAtom (1 / 2)) ≤
    (1 - 1 / 4) * (1 / 2) * acceptProb twoAtom (1 / 2)) := by
  rw [revenueCurve, quantilePrice_twoAtom_quarter, acceptProb_twoAtom]
  norm_num

/-- Without regularity the price-`E/2` conclusion fails for a single bidder: `q = 1/4`
gives `E = 1`, but the price `1/2` earns `1/2 * (1 - 3/4) = 1/8 < 1/4`. -/
example : exAnteObjective (fun _ : Fin 1 => twoAtom) (fun _ => 1 / 4) = 1 ∧
    (1 / 2 : ℝ) * (1 - ∏ _i : Fin 1, twoAtom.real (Iio (1 / 2))) < 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [exAnteObjective, Fin.sum_univ_one, revenueCurve, quantilePrice_twoAtom_quarter]
    norm_num
  · rw [Fin.prod_univ_one, real_Iio_eq_one_sub_acceptProb, acceptProb_twoAtom]
    norm_num

/-- The price of a quantile is attained even on an irregular law: price `4` sells with
probability `1/4`. -/
example : (1 / 4 : ℝ) ≤ acceptProb twoAtom (quantilePrice twoAtom (1 / 4)) :=
  le_acceptProb_quantilePrice twoAtom_Iio_zero (by norm_num)

/-! ### A heterogeneous triangular instance at the level of curves

Triangular revenue curves with peak `(q̄, v̄ q̄)` have tail `c / (p + c)` below `v̄`, where
`c = v̄ q̄ / (1 - q̄)`. Two such bidders, `(v̄, q̄) = (2, 1/2)` and `(3, 1/4)`, give `c = 2, 1`.
At `q = (1/2, 1/4)` the objective is `E = 1 + 3/4`, the threshold is `p = 7/8 < 2, 3`, and the
tails are `16/23` and `8/15`. This checks the finite core on these numbers; the triangular
laws themselves are not constructed as measures here. -/
example :
    let t : Fin 2 → ℝ := ![16 / 23, 8 / 15]
    let R : Fin 2 → ℝ := ![1, 3 / 4]
    (∑ i, R i) / 4 ≤ (∑ i, R i) / 2 * (1 - ∏ i, (1 - t i)) := by
  intro t R
  refine quarter_le_threshold_revenue (q := ![1 / 2, 1 / 4]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [t]
  · intro i; fin_cases i <;> norm_num [t]
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [R, Fin.sum_univ_two]
  · intro i _; fin_cases i <;> norm_num [t, R, Fin.sum_univ_two]

/-- Two triangular bidders earn `7/8 * (1 - (7/23) * (7/15)) = 259/345` at the threshold,
well above the guaranteed `7/16`. -/
example : (7 / 8 : ℝ) * (1 - (7 / 23) * (7 / 15)) = 259 / 345 ∧ (7 / 16 : ℝ) < 259 / 345 := by
  norm_num

/-! ### Zero revenue and the supremum form -/

example : exAnteObjective hetero (fun _ => 0) = 0 := by
  simp [exAnteObjective, revenueCurve]

/-- With no bidders the supremum form holds with `A = 0`. -/
example : exAnteObjective (fun _ : Fin 0 => unif) (fun _ => 0) ≤ 4 * 0 :=
  exAnteObjective_le_four_mul (fun _ : Fin 0 => unif) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (by simp) (fun p _ => by simp)

/-! ### Expected revenue under the product law, and given raw curves -/

/-- The integral form on the heterogeneous instance: expected receipt at the irrational
threshold under `Measure.pi hetero` is at least `E / 4`. -/
theorem hetero_integral :
    (Real.sqrt 2 / 2 + 1 / 4) / 4 ≤
      ∫ v, anonymousReceipt ((Real.sqrt 2 / 2 + 1 / 4) / 2) v ∂Measure.pi hetero := by
  have h := quarter_exAnteRevenue_le_expectedAnonymousRevenue hetero hetero_Iio_zero
    hetero_isRegular (q := ![1 / 2, 1 / 2]) (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
  rw [exAnteObjective_hetero] at h
  exact h (by positivity)

/-- Two uniform bidders: the expected receipt of price `1/4` is exactly `15/64`. -/
example : ∫ v, anonymousReceipt (1 / 4 : ℝ) v ∂Measure.pi (fun _ : Fin 2 => unif) = 15 / 64 := by
  rw [expectedAnonymousRevenue_eq, real_Iio_eq_one_sub_acceptProb,
    acceptProb_unif_of_mem (by norm_num) (by norm_num)]
  norm_num

/-- A given curve realized by the uniform law: `R q = q * (1 - q)` is concave on `[0, 1]`,
vanishes at `0`, and price `1 - q` sells with probability exactly `q`, higher prices less. -/
theorem unif_rawCurve {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ∃ v, acceptProb unif v = q ∧ (∀ w, v < w → acceptProb unif w < q) ∧
      q * (1 - q) = v * q := by
  refine ⟨1 - q, ?_, fun w hw => ?_, by ring⟩
  · rw [acceptProb_unif_of_mem (by linarith [hq.2]) (by linarith [hq.1])]
    ring
  · rcases le_or_gt w 1 with hw1 | hw1
    · rw [acceptProb_unif_of_mem (by linarith [hq.2]) hw1]
      linarith
    · rw [acceptProb_unif_of_one_lt hw1]
      exact hq.1

theorem concaveOn_unifCurve : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun q => q * (1 - q)) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]

/-- The supremum form applied to given curves: for two uniform bidders the ex ante
relaxation written with `R q = q * (1 - q)` is at most four times any bound on expected
anonymous-pricing revenue. -/
theorem unif_sSup_exAnte_le (A : ℝ)
    (hA : ∀ p, 0 ≤ p → ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 2 => unif) ≤ A) :
    sSup ((fun q => ∑ i, (fun _ : Fin 2 => fun x : ℝ => x * (1 - x)) i (q i)) ''
      {q : Fin 2 → ℝ | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1}) ≤ 4 * A :=
  sSup_exAnte_le_four_mul_of_expectedAnonymousRevenue_le (fun _ : Fin 2 => unif)
    (fun _ => unif_Iio_zero) (fun _ => concaveOn_unifCurve) (fun _ => by simp)
    (fun _ _ hq => unif_rawCurve hq) hA

/-! ### Sign controls for the finite steps -/

/-- The threshold step `sum_filter_le_mul_le` needs `p ≥ 0`: at `p = -1`, one term with `q = 0`
and `R = -1/2` passes the filter `R ≤ p * q`, and the filtered sum `-1/2` exceeds `p`. -/
example : (-1 : ℝ) < ∑ i ∈ (Finset.univ : Finset (Fin 1)) with
    (fun _ : Fin 1 => (-1 / 2 : ℝ)) i ≤ -1 * (fun _ : Fin 1 => (0 : ℝ)) i,
      (fun _ : Fin 1 => (-1 / 2 : ℝ)) i := by
  rw [Finset.sum_filter]
  norm_num

/-- `prod_mul_add_sum_le` needs `p > 0`: at `p = -1`, two terms with `a i = 2` and `r i = 1/2`
satisfy `a i * (p + r i) ≤ p`, but `(∏ a) * (p + ∑ r) = 0 > p`. -/
example : (2 : ℝ) * (-1 + 1 / 2) ≤ -1 ∧ ¬ ((2 : ℝ) * 2 * (-1 + (1 / 2 + 1 / 2)) ≤ -1) := by
  norm_num

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.prod_mul_add_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prod_mul_add_sum_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quarter_le_threshold_revenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quarter_le_threshold_revenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.chord_refusal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chord_refusal_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.real_Iio_mul_le_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms real_Iio_mul_le_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.le_acceptProb_quantilePrice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_acceptProb_quantilePrice

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.cdfQuantile_one_sub_le_quantilePrice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cdfQuantile_one_sub_le_quantilePrice

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quarter_exAnteObjective_le_anonymousPrice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quarter_exAnteObjective_le_anonymousPrice

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.exAnteObjective_le_four_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exAnteObjective_le_four_mul

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.revenueCurve_mul_refusal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenueCurve_mul_refusal_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.cdfQuantile_curve_mul_refusal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cdfQuantile_curve_mul_refusal_le

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.0.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.not_isRegular_twoAtom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_isRegular_twoAtom

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.0.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.hetero_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hetero_headline

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.revenueCurve_eq_of_acceptProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenueCurve_eq_of_acceptProb_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sSup_exAnte_le_four_mul_of_rawCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sSup_exAnte_le_four_mul_of_rawCurve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quarter_exAnteRevenue_le_expectedAnonymousRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quarter_exAnteRevenue_le_expectedAnonymousRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.exAnteRevenue_le_four_mul_of_expectedAnonymousRevenue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exAnteRevenue_le_four_mul_of_expectedAnonymousRevenue_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sSup_exAnte_le_four_mul_of_expectedAnonymousRevenue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sSup_exAnte_le_four_mul_of_expectedAnonymousRevenue_le

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.0.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.hetero_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hetero_integral

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.0.MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing.unif_sSup_exAnte_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unif_sSup_exAnte_le

end MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing
