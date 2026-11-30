/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.DigitSumDirichletConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.AbelSummation
import MathlibExt.NumberTheory.Digits.DigitSumPartialSum
import MathlibExt.NumberTheory.Digits.TrollopeDelange
import MathlibExt.NumberTheory.DigitSumDirichletConvolutionDigitSumAuxiliaryIsBigO
import MathlibExt.NumberTheory.Digits.DigitSumArithSqPartialSum
import MathlibExt.NumberTheory.Digits.DigitSumArithPowPartialSum

/-!
# Exact formulas for the reciprocal digit sums

For every base `q ≥ 2` and every real `x ≥ 1`, `digitSum_reciprocal_sums_eq` evaluates
the sums of `s_q(n) / n` and of `s_q(n) * log n / n` over `1 ≤ n ≤ x` as explicit
polylogarithmic main terms plus terms in the Trollope–Delange fluctuation, its integrals `G`,
`H`, the remainder `J` and its integrals `K`, `L`.

Source: Ka Lun Wong and Erdenebileg Erdenebat, *Asymptotics of Partial Sums of Dirichlet
Convolutions of Digital Sum Functions in Arbitrary Bases*, INTEGERS 26 (2026), Article A43,
Lemma 1 (`integers-2026-A43-lem-1`), equations (4) and (5).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Asymptotics Real

namespace digitSumReciprocalSumsEq

open MeasureTheory intervalIntegral

private noncomputable def digitSum (q n : ℕ) : ℝ := ((Nat.digits q n).sum : ℝ)

private theorem digitSum_zero (q : ℕ) : digitSum q 0 = 0 := by
  simp [digitSum]

private noncomputable def partialSum (q : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, digitSum q n

private theorem sum_Icc_zero_eq (w : ℕ → ℝ) (N : ℕ) (hw : w 0 = 0) :
    ∑ k ∈ Finset.Icc 0 N, w k = ∑ k ∈ Finset.Icc 1 N, w k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons, hw, zero_add,
    ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add]

private theorem partialSum_zero_eq (q : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, digitSum q k = partialSum q t :=
  sum_Icc_zero_eq (digitSum q) ⌊t⌋₊ (digitSum_zero q)

private noncomputable def slope (q : ℕ) : ℝ := ((q : ℝ) - 1) / (2 * log q)

private theorem partialSum_eq (q : ℕ) (hq : 2 ≤ q) {t : ℝ} (ht : 1 ≤ t) :
    partialSum q t = slope q * t * log t + t * trollopeDelangeFluctuation q (log t / log q) +
      digitSumRemainder q t := by
  have h := digitSum_partialSum_trollopeDelange q hq t ht
  simp only [partialSum, digitSum, slope, digitSumRemainder]
  rw [h]
  ring

private theorem delangeIntegrand_intervalIntegrable (q : ℕ) (a b : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => ((⌊(q : ℝ) * t⌋ : ℝ) - q * ⌊t⌋ - ((q : ℝ) - 1) / 2)) volume a b := by
  have hf : Monotone (fun u : ℝ ↦ (⌊u⌋ : ℝ)) := fun _ _ h ↦
    Int.cast_le.mpr (Int.floor_le_floor h)
  have hqf : Monotone (fun u : ℝ ↦ (⌊(q : ℝ) * u⌋ : ℝ)) :=
    hf.comp (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q))
  exact (hqf.intervalIntegrable.sub (hf.intervalIntegrable.const_mul _)).sub
    intervalIntegrable_const

private theorem delangeIntegral_continuous (q : ℕ) :
    Continuous (trollopeDelangeIntegral q) :=
  continuous_primitive (delangeIntegrand_intervalIntegrable q) 0

private theorem series_measurable (q : ℕ) : Measurable (trollopeDelangeSeries q) := by
  have hcont := delangeIntegral_continuous q
  change Measurable fun x => trollopeDelangeSeries q x
  simp only [trollopeDelangeSeries]
  exact Measurable.tsum fun r ↦
    ((hcont.comp (continuous_const.mul continuous_id')).div_const _).measurable

private theorem fluctuation_measurable (q : ℕ) (hq : 2 ≤ q) :
    Measurable (trollopeDelangeFluctuation q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hfloor : Measurable (fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℤ => (n : ℝ))).comp Int.measurable_floor
  have e1 : Measurable (fun x : ℝ => 1 + ((⌊x⌋ : ℤ) : ℝ) - x) :=
    (measurable_const.add hfloor).sub measurable_id
  have e2 : Measurable (fun x : ℝ => x - ((⌊x⌋ : ℤ) : ℝ) - 1) :=
    (measurable_id.sub hfloor).sub measurable_const
  have rpow1 : Measurable (fun x : ℝ => (q : ℝ) ^ (1 + ((⌊x⌋ : ℤ) : ℝ) - x)) :=
    (Real.continuous_const_rpow hq0).measurable.comp e1
  have rpow2 : Measurable (fun x : ℝ => (q : ℝ) ^ (x - ((⌊x⌋ : ℤ) : ℝ) - 1)) :=
    (Real.continuous_const_rpow hq0).measurable.comp e2
  have hseries := series_measurable q
  change Measurable fun x => trollopeDelangeFluctuation q x
  simp only [trollopeDelangeFluctuation]
  exact (measurable_const.mul e1).add (rpow1.mul (hseries.comp rpow2))

private theorem remainder_measurable (q : ℕ) : Measurable (digitSumRemainder q) := by
  have hfloor : Measurable (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  have hdigit : Measurable (fun x : ℝ => ((Nat.digits q ⌊x⌋₊).sum : ℝ)) :=
    (Measurable.of_discrete
      (f := fun n : ℕ => ((Nat.digits q n).sum : ℝ))).comp Nat.measurable_floor
  have hseries := series_measurable q
  change Measurable fun x => digitSumRemainder q x
  simp only [digitSumRemainder]
  exact (((measurable_const.add hfloor).sub measurable_id).mul hdigit).sub hseries

private theorem inv_intervalIntegrable {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u : ℝ => u⁻¹) volume (1 : ℝ) x := by
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 x := by
    rw [Set.uIcc_of_le hx, Set.mem_Icc]
    intro h
    linarith [h.1]
  exact (continuousOn_inv₀.mono
    (Set.subset_compl_singleton_iff.mpr h0)).intervalIntegrable

private theorem fluctInner_measurable (q : ℕ) (hq : 2 ≤ q) :
    Measurable (fun v : ℝ => trollopeDelangeFluctuation q (log v / log q) / v) :=
  Measurable.div ((fluctuation_measurable q hq).comp
    (Measurable.div Real.measurable_log measurable_const)) measurable_id

private theorem fluctInner_integrableOn (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (fun v : ℝ => trollopeDelangeFluctuation q (log v / log q) / v)
      (Set.Ioc 1 x) volume := by
  obtain ⟨CF, hCF⟩ := (digitSum_auxiliary_isBigO q hq).2.1
  have hinv : IntegrableOn (fun u : ℝ => CF * u⁻¹) (Set.Ioc 1 x) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      (inv_intervalIntegrable hx)).const_mul CF
  refine Integrable.mono' hinv (fluctInner_measurable q hq).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun v hv => ?_
  have hv0 : (0 : ℝ) < v := by
    have := (Set.mem_Ioc.mp hv).1
    linarith
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv0]
  calc |trollopeDelangeFluctuation q (log v / log ↑q)| / v
        ≤ CF / v := div_le_div_of_nonneg_right (hCF _) hv0.le
    _ = CF * v⁻¹ := div_eq_mul_inv _ _

private theorem remainderInner_measurable (q : ℕ) :
    Measurable (fun v : ℝ => digitSumRemainder q v / v ^ 2) :=
  Measurable.div (remainder_measurable q) (measurable_id.pow_const 2)

private theorem abs_remainder_le_add (q : ℕ) {Ch : ℝ}
    (hCh : ∀ x : ℝ, |trollopeDelangeSeries q x| ≤ Ch) {v : ℝ} (hv : 1 ≤ v) :
    |digitSumRemainder q v| ≤ v + Ch := by
  have hv0 : (0 : ℝ) ≤ v := zero_le_one.trans hv
  have hstep0 : (0 : ℝ) ≤ 1 + (⌊v⌋₊ : ℝ) - v := by
    have h := Nat.lt_floor_add_one v
    linarith
  have hstep1 : (1 : ℝ) + (⌊v⌋₊ : ℝ) - v ≤ 1 := by linarith [Nat.floor_le hv0]
  have hS0 : (0 : ℝ) ≤ ((Nat.digits q ⌊v⌋₊).sum : ℝ) := Nat.cast_nonneg _
  have hSle : ((Nat.digits q ⌊v⌋₊).sum : ℝ) ≤ v :=
    (Nat.cast_le.mpr (Nat.digit_sum_le q ⌊v⌋₊)).trans (Nat.floor_le hv0)
  have hJ : digitSumRemainder q v = (1 + (⌊v⌋₊ : ℝ) - v) *
      ((Nat.digits q ⌊v⌋₊).sum : ℝ) - trollopeDelangeSeries q v := rfl
  rw [hJ]
  calc |(1 + (⌊v⌋₊ : ℝ) - v) * ((Nat.digits q ⌊v⌋₊).sum : ℝ) -
          trollopeDelangeSeries q v|
        ≤ |(1 + (⌊v⌋₊ : ℝ) - v) * ((Nat.digits q ⌊v⌋₊).sum : ℝ)| +
          |trollopeDelangeSeries q v| := abs_sub _ _
    _ = (1 + (⌊v⌋₊ : ℝ) - v) * ((Nat.digits q ⌊v⌋₊).sum : ℝ) +
          |trollopeDelangeSeries q v| := by
        rw [abs_mul, abs_of_nonneg hstep0, abs_of_nonneg hS0]
    _ ≤ v + Ch := by
        have hmul : (1 + (⌊v⌋₊ : ℝ) - v) * ((Nat.digits q ⌊v⌋₊).sum : ℝ) ≤ v :=
          (mul_le_of_le_one_left hS0 hstep1).trans hSle
        linarith [hmul, hCh v]

private theorem remainderInner_integrableOn (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (fun v : ℝ => digitSumRemainder q v / v ^ 2)
      (Set.Ioc 1 x) volume := by
  obtain ⟨Ch, hCh⟩ := digitSum_reciprocal_fluctuation_sum_le.series_bounded hq
  have hbound : IntegrableOn (fun v : ℝ => (v + Ch) / v ^ 2) (Set.Ioc 1 x) volume := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    exact (continuousOn_id.add continuousOn_const).div (continuousOn_id.pow 2)
      fun v hv => pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le hv.1))
  refine Integrable.mono' hbound (remainderInner_measurable q).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun v hv => ?_
  have hv0 : (0 : ℝ) < v := by
    have := (Set.mem_Ioc.mp hv).1
    linarith
  have hv1 : (1 : ℝ) ≤ v := le_of_lt (Set.mem_Ioc.mp hv).1
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hv0 2)]
  exact div_le_div_of_nonneg_right (abs_remainder_le_add q hCh hv1) (pow_pos hv0 2).le

private theorem triangle_indicator_eq (φ : ℝ → ℝ) :
    Function.uncurry (fun u v : ℝ => (Set.Iio u).indicator φ v / u)
      = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ => φ p.2 / p.1) := by
  funext ⟨u, v⟩
  change (Set.Iio u).indicator φ v / u = _
  by_cases h : v < u
  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (fun hh => h (Set.mem_Iio.mp hh)),
      Set.indicator_of_notMem h, zero_div]

private theorem doubleIntegral_swap {φ : ℝ → ℝ} {x : ℝ} (hx : 1 ≤ x)
    (hφ : Measurable φ) (hint : IntegrableOn φ (Set.Ioc 1 x) volume) :
    ∫ u in (1 : ℝ)..x, (∫ v in (1 : ℝ)..u, φ v) / u
      = ∫ v in (1 : ℝ)..x, φ v * (log x - log v) := by
  have hinv : Integrable (fun u : ℝ => u⁻¹) (volume.restrict (Set.uIoc 1 x)) := by
    rw [Set.uIoc_of_le hx]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (inv_intervalIntegrable hx)
  have hnorm : Integrable (fun v : ℝ => ‖φ v‖) (volume.restrict (Set.Ioc 1 x)) :=
    Integrable.norm hint
  have hprod : Integrable (fun p : ℝ × ℝ => (p.1)⁻¹ * ‖φ p.2‖)
      ((volume.restrict (Set.uIoc 1 x)).prod (volume.restrict (Set.Ioc 1 x))) :=
    Integrable.mul_prod hinv hnorm
  have htri : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hψ : Measurable (fun p : ℝ × ℝ => φ p.2 / p.1) :=
    Measurable.div (hφ.comp measurable_snd) measurable_fst
  have hFint : Integrable
      (Function.uncurry fun u v : ℝ => (Set.Iio u).indicator φ v / u)
      ((volume.restrict (Set.uIoc 1 x)).prod (volume.restrict (Set.Ioc 1 x))) := by
    rw [triangle_indicator_eq]
    refine Integrable.mono' hprod (Measurable.indicator hψ htri).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le hx, Measure.prod_restrict,
      ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Eventually.of_forall fun p hp => ?_
    obtain ⟨u, v⟩ := p
    simp only [Set.mem_prod, Set.mem_Ioc] at hp
    obtain ⟨⟨hu1, -⟩, -⟩ := hp
    have hu0 : (0 : ℝ) < u := zero_lt_one.trans hu1
    by_cases h : v < u
    · rw [Set.indicator_of_mem h, norm_div]
      have hu_norm : ‖u‖ = u := by rw [Real.norm_eq_abs, abs_of_pos hu0]
      rw [hu_norm, div_eq_mul_inv]
      exact (mul_comm _ _).le
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hu0.le) (norm_nonneg _)
  have hswap := intervalIntegral_integral_swap
    (f := fun u v : ℝ => (Set.Iio u).indicator φ v / u)
    (μ := volume.restrict (Set.Ioc 1 x)) hFint
  have hLHS : (∫ u in (1 : ℝ)..x,
          ∫ v, (Set.Iio u).indicator φ v / u ∂(volume.restrict (Set.Ioc 1 x)))
      = ∫ u in (1 : ℝ)..x, (∫ v in (1 : ℝ)..u, φ v) / u := by
    rw [integral_of_le hx, integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hu1 : (1 : ℝ) ≤ u := le_of_lt (Set.mem_Ioc.mp hu).1
    change (∫ v in Set.Ioc 1 x, (Set.Iio u).indicator φ v / u ∂volume) = _
    have hcongr : (∫ v in Set.Ioc 1 x, (Set.Iio u).indicator φ v / u ∂volume)
        = ∫ v in Set.Ioc 1 x, u⁻¹ * (Set.Iio u).indicator φ v ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
      rw [div_eq_mul_inv, mul_comm]
    have hset : Set.Ioc (1 : ℝ) x ∩ Set.Iio u = Set.Ioo 1 u := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hv1, -⟩, hvu⟩
        exact ⟨hv1, hvu⟩
      · rintro ⟨hv1, hvu⟩
        exact ⟨⟨hv1, (hvu.trans_le (Set.mem_Ioc.mp hu).2).le⟩, hvu⟩
    rw [hcongr, MeasureTheory.integral_const_mul, setIntegral_indicator measurableSet_Iio, hset,
      ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hu1, div_eq_mul_inv, mul_comm]
  have hRHS : (∫ v, (∫ u in (1 : ℝ)..x, (Set.Iio u).indicator φ v / u)
        ∂(volume.restrict (Set.Ioc 1 x)))
      = ∫ v in (1 : ℝ)..x, φ v * (log x - log v) := by
    show (∫ v in Set.Ioc 1 x, (∫ u in (1 : ℝ)..x, (Set.Iio u).indicator φ v / u)
      ∂volume) = _
    conv_rhs => rw [integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
    have hv1 : (1 : ℝ) < v := (Set.mem_Ioc.mp hv).1
    have hvx : v ≤ x := (Set.mem_Ioc.mp hv).2
    have hx0 : (0 : ℝ) < x := zero_lt_one.trans_le hx
    have hv0 : (0 : ℝ) < v := zero_lt_one.trans hv1
    rw [integral_of_le hx]
    have hcongr : (∫ u in Set.Ioc 1 x, (Set.Iio u).indicator φ v / u ∂volume)
        = ∫ u in Set.Ioc 1 x, (Set.Ioi v).indicator (fun u => φ v * u⁻¹) u ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
      by_cases h : v < u
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr h),
          Set.indicator_of_mem (Set.mem_Ioi.mpr h), div_eq_mul_inv]
      · rw [Set.indicator_of_notMem (fun hh => h (Set.mem_Iio.mp hh)),
          Set.indicator_of_notMem (fun hh => h (Set.mem_Ioi.mp hh)), zero_div]
    have hset : Set.Ioc (1 : ℝ) x ∩ Set.Ioi v = Set.Ioc v x := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨-, hux⟩, hvu⟩
        exact ⟨hvu, hux⟩
      · rintro ⟨hvu, hux⟩
        exact ⟨⟨hv1.trans hvu, hux⟩, hvu⟩
    rw [hcongr, setIntegral_indicator measurableSet_Ioi, hset, MeasureTheory.integral_const_mul,
      ← integral_of_le hvx, integral_inv_of_pos hv0 hx0, log_div hx0.ne' hv0.ne']
  rw [← hLHS, ← hRHS]
  exact hswap

private theorem integrableOn_mul_continuousOn {φ ψ : ℝ → ℝ} {x : ℝ}
    (hφ : IntegrableOn φ (Set.Ioc 1 x) volume)
    (hψ : ContinuousOn ψ (Set.Icc 1 x)) :
    IntegrableOn (fun t => ψ t * φ t) (Set.Ioc 1 x) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Set.Ioc 1 x)) :=
    (hψ.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine Integrable.bdd_mul (c := C) hφ hψm ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun t ht => ?_
  exact hC t (Set.Ioc_subset_Icc_self ht)

private theorem integral_log_moment {x : ℝ} (hx : 1 ≤ x) (j : ℕ) :
    (∫ t in (1 : ℝ)..x, log t ^ (j + 1) / t) = log x ^ (j + 2) / ((j : ℝ) + 2) := by
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u : ℝ ↦ log u ^ (j + 2) / ((j : ℝ) + 2)) (log t ^ (j + 1) / t) t := by
    convert ((hasDerivAt_log ht.ne').pow (j + 2)).div_const ((j : ℝ) + 2) using 1
    push_cast
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun t ht ↦
    hderiv t (zero_lt_one.trans_le (Set.uIcc_of_le hx ▸ ht).1))]
  · simp
  · have hlog : ContinuousOn log (Set.Icc 1 x) :=
      continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
    exact ((hlog.pow _).div continuousOn_id fun _ ht ↦
      (zero_lt_one.trans_le ht.1).ne').intervalIntegrable_of_Icc hx

private theorem fluct_integral_eq (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, trollopeDelangeFluctuation q (log t / log q) * (log t - 1) / t
      = (log x - 1) * digitSumFluctuationIntegral q x -
        digitSumFluctuationDoubleIntegral q x := by
  have hφ := fluctInner_integrableOn q hq hx
  have hswap := doubleIntegral_swap
    (φ := fun v : ℝ => trollopeDelangeFluctuation q (log v / log q) / v)
    hx (fluctInner_measurable q hq) hφ
  have hInt : IntervalIntegrable
      (fun t : ℝ => trollopeDelangeFluctuation q (log t / log q) / t) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hφ
  have hlogC : ContinuousOn (fun t : ℝ => log x - log t) (Set.Icc 1 x) :=
    continuousOn_const.sub
      (continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne')
  have hB : IntervalIntegrable
      (fun t : ℝ => (log x - log t) *
        (trollopeDelangeFluctuation q (log t / log q) / t)) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (integrableOn_mul_continuousOn hφ hlogC)
  have hA : IntervalIntegrable
      (fun t : ℝ => (log x - 1) *
        (trollopeDelangeFluctuation q (log t / log q) / t)) volume 1 x :=
    hInt.const_mul (log x - 1)
  have hcongr :
      (∫ t in (1 : ℝ)..x, trollopeDelangeFluctuation q (log t / log q) * (log t - 1) / t)
        = ∫ t in (1 : ℝ)..x, ((log x - 1) *
          (trollopeDelangeFluctuation q (log t / log q) / t)
          - (log x - log t) * (trollopeDelangeFluctuation q (log t / log q) / t)) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hA' : (∫ t in (1 : ℝ)..x, (log x - 1) *
        (trollopeDelangeFluctuation q (log t / log q) / t))
      = (log x - 1) * ∫ t in (1 : ℝ)..x,
        trollopeDelangeFluctuation q (log t / log q) / t :=
    intervalIntegral.integral_const_mul _ _
  have hG : (∫ t in (1 : ℝ)..x, trollopeDelangeFluctuation q (log t / log q) / t)
      = digitSumFluctuationIntegral q x := rfl
  have hB' : (∫ t in (1 : ℝ)..x, (log x - log t) *
        (trollopeDelangeFluctuation q (log t / log q) / t))
      = ∫ v in (1 : ℝ)..x, trollopeDelangeFluctuation q (log v / log q) / v *
        (log x - log v) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hH : (∫ u in (1 : ℝ)..x, (∫ v in (1 : ℝ)..u,
      trollopeDelangeFluctuation q (log v / log q) / v) / u)
      = digitSumFluctuationDoubleIntegral q x := rfl
  rw [hcongr, intervalIntegral.integral_sub hA hB, hA', hG, hB', ← hswap, hH]

private theorem remainder_integral_eq (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, digitSumRemainder q t * (log t - 1) / t ^ 2
      = (log x - 1) * digitSumRemainderIntegral q x -
        digitSumRemainderDoubleIntegral q x := by
  have hφ := remainderInner_integrableOn q hq hx
  have hswap := doubleIntegral_swap
    (φ := fun v : ℝ => digitSumRemainder q v / v ^ 2)
    hx (remainderInner_measurable q) hφ
  have hInt : IntervalIntegrable
      (fun t : ℝ => digitSumRemainder q t / t ^ 2) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hφ
  have hlogC : ContinuousOn (fun t : ℝ => log x - log t) (Set.Icc 1 x) :=
    continuousOn_const.sub
      (continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne')
  have hB : IntervalIntegrable
      (fun t : ℝ => (log x - log t) * (digitSumRemainder q t / t ^ 2)) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (integrableOn_mul_continuousOn hφ hlogC)
  have hA : IntervalIntegrable
      (fun t : ℝ => (log x - 1) * (digitSumRemainder q t / t ^ 2)) volume 1 x :=
    hInt.const_mul (log x - 1)
  have hcongr :
      (∫ t in (1 : ℝ)..x, digitSumRemainder q t * (log t - 1) / t ^ 2)
        = ∫ t in (1 : ℝ)..x, ((log x - 1) * (digitSumRemainder q t / t ^ 2)
          - (log x - log t) * (digitSumRemainder q t / t ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hA' : (∫ t in (1 : ℝ)..x, (log x - 1) * (digitSumRemainder q t / t ^ 2))
      = (log x - 1) * ∫ t in (1 : ℝ)..x, digitSumRemainder q t / t ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hK : (∫ t in (1 : ℝ)..x, digitSumRemainder q t / t ^ 2)
      = digitSumRemainderIntegral q x := rfl
  have hB' : (∫ t in (1 : ℝ)..x, (log x - log t) * (digitSumRemainder q t / t ^ 2))
      = ∫ v in (1 : ℝ)..x, digitSumRemainder q v / v ^ 2 * (log x - log v) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hL : (∫ u in (1 : ℝ)..x, (∫ v in (1 : ℝ)..u, digitSumRemainder q v / v ^ 2) / u)
      = digitSumRemainderDoubleIntegral q x := rfl
  rw [hcongr, intervalIntegral.integral_sub hA hB, hA', hK, hB', ← hswap, hL]

private noncomputable def invWeight : ℝ → ℝ := fun t => t⁻¹

private noncomputable def invWeightDeriv : ℝ → ℝ := fun t => -((t ^ 2)⁻¹)

private theorem hasDerivAt_invWeight {t : ℝ} (ht : 0 < t) :
    HasDerivAt invWeight (invWeightDeriv t) t :=
  hasDerivAt_inv ht.ne'

private noncomputable def logWeight : ℝ → ℝ := fun t => log t / t

private noncomputable def logWeightDeriv : ℝ → ℝ := fun t => (1 - log t) / t ^ 2

private theorem hasDerivAt_logWeight {t : ℝ} (ht : 0 < t) :
    HasDerivAt logWeight (logWeightDeriv t) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have h := (hasDerivAt_log ht0).div (hasDerivAt_id t) ht0
  convert h using 1
  · rfl
  · simp only [logWeightDeriv, id_eq]
    field_simp

private theorem abel_eq (q : ℕ) (g g' : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x)
    (hderiv : ∀ t ∈ Set.Icc 1 x, HasDerivAt g (g' t) t)
    (hg'int : IntervalIntegrable g' volume 1 x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * digitSum q n)
      = g x * partialSum q x - ∫ t in (1 : ℝ)..x, g' t * partialSum q t := by
  have hderiv_eq : Set.EqOn (deriv g) g' (Set.Icc 1 x) := fun t ht ↦ (hderiv t ht).deriv
  have hgIcc : IntegrableOn g' (Set.Icc 1 x) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hg'int
  have hAbel := sum_mul_eq_sub_integral_mul₀ (digitSum q) (digitSum_zero q) x
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (hgIcc.congr_fun (fun _ ht ↦ (hderiv_eq ht).symm) measurableSet_Icc)
  have hw0 : (fun k : ℕ => g (k : ℝ) * digitSum q k) 0 = 0 := by simp [digitSum_zero]
  have hsplit : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, g (k : ℝ) * digitSum q k)
      = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, g (k : ℝ) * digitSum q k :=
    sum_Icc_zero_eq _ _ hw0
  have h0mod : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, digitSum q k) = partialSum q x :=
    partialSum_zero_eq q x
  have hi : (∫ t in Set.Ioc 1 x, deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, digitSum q k ∂volume)
      = ∫ t in (1 : ℝ)..x, g' t * partialSum q t := by
    rw [integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    rw [partialSum_zero_eq, hderiv_eq (Set.Ioc_subset_Icc_self ht)]
  rw [hsplit, h0mod, hi] at hAbel
  exact hAbel

private theorem abel_inv (q : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ * digitSum q n)
      = x⁻¹ * partialSum q x - ∫ t in (1 : ℝ)..x, -((t ^ 2)⁻¹) * partialSum q t := by
  have hg'int : IntervalIntegrable invWeightDeriv volume 1 x := by
    have h2 : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc 1 x) :=
      (continuousOn_id.pow 2).inv₀ (s := Set.Icc 1 x)
        fun t ht ↦ pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le ht.1))
    exact h2.neg.intervalIntegrable_of_Icc hx
  exact abel_eq q invWeight invWeightDeriv hx
    (fun t ht ↦ hasDerivAt_invWeight (zero_lt_one.trans_le ht.1)) hg'int

private theorem abel_log (q : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (log n / n) * digitSum q n)
      = (log x / x) * partialSum q x -
        ∫ t in (1 : ℝ)..x, ((1 - log t) / t ^ 2) * partialSum q t := by
  have hlog : ContinuousOn log (Set.Icc 1 x) :=
    continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hg'int : IntervalIntegrable logWeightDeriv volume 1 x := by
    have h : ContinuousOn (fun t : ℝ => (1 - log t) / t ^ 2) (Set.Icc 1 x) :=
      (continuousOn_const.sub hlog).div (continuousOn_id.pow 2)
        fun t ht ↦ pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le ht.1))
    exact h.intervalIntegrable_of_Icc hx
  exact abel_eq q logWeight logWeightDeriv hx
    (fun t ht ↦ hasDerivAt_logWeight (zero_lt_one.trans_le ht.1)) hg'int

end digitSumReciprocalSumsEq

/-- **Exact formulas for the reciprocal digit sums.** Let $q \ge 2$ be an integer and let $s_q(n)$
denote the sum of the base-$q$ digits of $n$. Let $F$ be the Trollope–Delange fluctuation and $J$
the remainder of the Trollope–Delange formula in base $q$, and for real $x$ put
$G(x) = \int_1^x F(\log u / \log q) \, du / u$, $H(x) = \int_1^x G(u) \, du / u$,
$K(x) = \int_1^x J(u) \, du / u^2$ and $L(x) = \int_1^x K(u) \, du / u$. Then for every real
number $x \ge 1$,
$$\sum_{n=1}^{\lfloor x \rfloor} \frac{s_q(n)}{n} = \frac{(q - 1) \log^2 x}{4 \log q} +
\frac{(q - 1) \log x}{2 \log q} + F\left(\frac{\log x}{\log q}\right) + G(x) + \frac{J(x)}{x} +
K(x)$$
and
$$\sum_{n=1}^{\lfloor x \rfloor} \frac{s_q(n) \log n}{n} = \frac{(q - 1) \log^3 x}{6 \log q} +
\frac{(q - 1) \log^2 x}{4 \log q} + \log x \cdot F\left(\frac{\log x}{\log q}\right) +
(\log x - 1) \, G(x) - H(x) + \frac{J(x) \log x}{x} + (\log x - 1) \, K(x) - L(x).$$

Source: Ka Lun Wong and Erdenebileg Erdenebat, *Asymptotics of Partial Sums of Dirichlet
Convolutions of Digital Sum Functions in Arbitrary Bases*, INTEGERS 26 (2026), Article A43,
Lemma 1 (`integers-2026-A43-lem-1`), equations (4) and (5). -/
public theorem digitSum_reciprocal_sums_eq (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) / n =
        ((q : ℝ) - 1) * log x ^ 2 / (4 * log q) + ((q : ℝ) - 1) * log x / (2 * log q) +
          trollopeDelangeFluctuation q (log x / log q) + digitSumFluctuationIntegral q x +
          digitSumRemainder q x / x + digitSumRemainderIntegral q x ∧
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) * log n / n =
        ((q : ℝ) - 1) * log x ^ 3 / (6 * log q) + ((q : ℝ) - 1) * log x ^ 2 / (4 * log q) +
          log x * trollopeDelangeFluctuation q (log x / log q) +
          (log x - 1) * digitSumFluctuationIntegral q x -
          digitSumFluctuationDoubleIntegral q x + digitSumRemainder q x * log x / x +
          (log x - 1) * digitSumRemainderIntegral q x - digitSumRemainderDoubleIntegral q x
    := by
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans_le hx
  have hx0' : x ≠ 0 := hx0.ne'
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlogq : (0 : ℝ) < log q := log_pos hq1
  have hlogq' : log (q : ℝ) ≠ 0 := hlogq.ne'
  have hlog : ContinuousOn log (Set.Icc 1 x) :=
    continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have h0 : (∫ t in (1 : ℝ)..x, log t / t) = log x ^ 2 / 2 := by
    simpa using digitSumReciprocalSumsEq.integral_log_moment hx 0
  have h1 : (∫ t in (1 : ℝ)..x, log t ^ 2 / t) = log x ^ 3 / 3 := by
    have h := digitSumReciprocalSumsEq.integral_log_moment hx 1
    norm_num at h
    exact h
  refine ⟨?_, ?_⟩
  · have hdigit : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, digitSumReciprocalSumsEq.digitSum q n / (n : ℝ) := rfl
    rw [hdigit]
    have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, digitSumReciprocalSumsEq.digitSum q n / (n : ℝ))
        = x⁻¹ * digitSumReciprocalSumsEq.partialSum q x -
          ∫ t in (1 : ℝ)..x, -((t ^ 2)⁻¹) *
            digitSumReciprocalSumsEq.partialSum q t := by
      have h := digitSumReciprocalSumsEq.abel_inv q hx
      rw [← h]
      apply Finset.sum_congr rfl
      intro n _
      exact div_eq_inv_mul _ _
    have hA : IntervalIntegrable
        (fun t : ℝ => (-digitSumReciprocalSumsEq.slope q) * (log t / t)) MeasureTheory.volume 1 x :=
      ((hlog.div continuousOn_id
        fun t ht ↦ ne_of_gt (zero_lt_one.trans_le ht.1)).intervalIntegrable_of_Icc
        hx).const_mul _
    have hB : IntervalIntegrable
        (fun t : ℝ => trollopeDelangeFluctuation q (log t / log q) / t) MeasureTheory.volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        (digitSumReciprocalSumsEq.fluctInner_integrableOn q hq hx)
    have hC : IntervalIntegrable (fun t : ℝ => digitSumRemainder q t / t ^ 2)
        MeasureTheory.volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        (digitSumReciprocalSumsEq.remainderInner_integrableOn q hq hx)
    have hAeval : (∫ t in (1 : ℝ)..x,
          (-digitSumReciprocalSumsEq.slope q) * (log t / t))
        = (-digitSumReciprocalSumsEq.slope q) * (log x ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, h0]
    have hGeval : (∫ t in (1 : ℝ)..x, trollopeDelangeFluctuation q (log t / log q) / t)
        = digitSumFluctuationIntegral q x := rfl
    have hKeval : (∫ t in (1 : ℝ)..x, digitSumRemainder q t / t ^ 2)
        = digitSumRemainderIntegral q x := rfl
    have hInt : (∫ t in (1 : ℝ)..x, -((t ^ 2)⁻¹) *
          digitSumReciprocalSumsEq.partialSum q t)
        = (-digitSumReciprocalSumsEq.slope q) * (log x ^ 2 / 2) -
          digitSumFluctuationIntegral q x - digitSumRemainderIntegral q x := by
      have hcongr : (∫ t in (1 : ℝ)..x, -((t ^ 2)⁻¹) *
            digitSumReciprocalSumsEq.partialSum q t)
          = ∫ t in (1 : ℝ)..x, (((-digitSumReciprocalSumsEq.slope q) * (log t / t)
            - trollopeDelangeFluctuation q (log t / log q) / t)
            - digitSumRemainder q t / t ^ 2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        have ht1 : (1 : ℝ) ≤ t := (Set.uIcc_of_le hx ▸ ht).1
        have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans_le ht1)
        rw [digitSumReciprocalSumsEq.partialSum_eq q hq ht1]
        field_simp
        ring
      rw [hcongr, intervalIntegral.integral_sub (hA.sub hB) hC,
        intervalIntegral.integral_sub hA hB, hAeval, hGeval, hKeval]
    rw [hsum, hInt, digitSumReciprocalSumsEq.partialSum_eq q hq hx]
    simp only [digitSumReciprocalSumsEq.slope]
    field_simp
    ring
  · have hdigit : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) * log n / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          digitSumReciprocalSumsEq.digitSum q n * log n / (n : ℝ) := rfl
    rw [hdigit]
    have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          digitSumReciprocalSumsEq.digitSum q n * log n / (n : ℝ))
        = (log x / x) * digitSumReciprocalSumsEq.partialSum q x -
          ∫ t in (1 : ℝ)..x, ((1 - log t) / t ^ 2) *
            digitSumReciprocalSumsEq.partialSum q t := by
      have h := digitSumReciprocalSumsEq.abel_log q hx
      rw [← h]
      apply Finset.sum_congr rfl
      intro n _
      ring
    have hM1 : IntervalIntegrable
        (fun t : ℝ => digitSumReciprocalSumsEq.slope q * (log t / t)) MeasureTheory.volume 1 x :=
      ((hlog.div continuousOn_id
        fun t ht ↦ ne_of_gt (zero_lt_one.trans_le ht.1)).intervalIntegrable_of_Icc
        hx).const_mul _
    have hM2 : IntervalIntegrable
        (fun t : ℝ => digitSumReciprocalSumsEq.slope q * (log t ^ 2 / t))
        MeasureTheory.volume 1 x :=
      (((hlog.pow 2).div continuousOn_id
        fun t ht ↦ ne_of_gt (zero_lt_one.trans_le ht.1)).intervalIntegrable_of_Icc
        hx).const_mul _
    have hψ : ContinuousOn (fun t : ℝ => log t - 1) (Set.Icc 1 x) :=
      hlog.sub continuousOn_const
    have hF : IntervalIntegrable
        (fun t : ℝ => (log t - 1) *
          (trollopeDelangeFluctuation q (log t / log q) / t)) MeasureTheory.volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        (digitSumReciprocalSumsEq.integrableOn_mul_continuousOn
          (digitSumReciprocalSumsEq.fluctInner_integrableOn q hq hx) hψ)
    have hJ : IntervalIntegrable
        (fun t : ℝ => (log t - 1) * (digitSumRemainder q t / t ^ 2)) MeasureTheory.volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        (digitSumReciprocalSumsEq.integrableOn_mul_continuousOn
          (digitSumReciprocalSumsEq.remainderInner_integrableOn q hq hx) hψ)
    have hM1eval : (∫ t in (1 : ℝ)..x,
          digitSumReciprocalSumsEq.slope q * (log t / t))
        = digitSumReciprocalSumsEq.slope q * (log x ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, h0]
    have hM2eval : (∫ t in (1 : ℝ)..x,
          digitSumReciprocalSumsEq.slope q * (log t ^ 2 / t))
        = digitSumReciprocalSumsEq.slope q * (log x ^ 3 / 3) := by
      rw [intervalIntegral.integral_const_mul, h1]
    have hFeval : (∫ t in (1 : ℝ)..x, (log t - 1) *
          (trollopeDelangeFluctuation q (log t / log q) / t))
        = (log x - 1) * digitSumFluctuationIntegral q x -
          digitSumFluctuationDoubleIntegral q x := by
      have hcongrF : (∫ t in (1 : ℝ)..x, (log t - 1) *
            (trollopeDelangeFluctuation q (log t / log q) / t))
          = ∫ t in (1 : ℝ)..x, trollopeDelangeFluctuation q (log t / log q) *
            (log t - 1) / t := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      rw [hcongrF]
      exact digitSumReciprocalSumsEq.fluct_integral_eq q hq hx
    have hJeval : (∫ t in (1 : ℝ)..x, (log t - 1) * (digitSumRemainder q t / t ^ 2))
        = (log x - 1) * digitSumRemainderIntegral q x -
          digitSumRemainderDoubleIntegral q x := by
      have hcongrJ : (∫ t in (1 : ℝ)..x, (log t - 1) * (digitSumRemainder q t / t ^ 2))
          = ∫ t in (1 : ℝ)..x, digitSumRemainder q t * (log t - 1) / t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      rw [hcongrJ]
      exact digitSumReciprocalSumsEq.remainder_integral_eq q hq hx
    have hInt : (∫ t in (1 : ℝ)..x, ((1 - log t) / t ^ 2) *
          digitSumReciprocalSumsEq.partialSum q t)
        = digitSumReciprocalSumsEq.slope q * (log x ^ 2 / 2) -
          digitSumReciprocalSumsEq.slope q * (log x ^ 3 / 3) -
          ((log x - 1) * digitSumFluctuationIntegral q x -
            digitSumFluctuationDoubleIntegral q x) -
          ((log x - 1) * digitSumRemainderIntegral q x -
            digitSumRemainderDoubleIntegral q x) := by
      have hcongr : (∫ t in (1 : ℝ)..x, ((1 - log t) / t ^ 2) *
            digitSumReciprocalSumsEq.partialSum q t)
          = ∫ t in (1 : ℝ)..x, ((digitSumReciprocalSumsEq.slope q * (log t / t)
            - digitSumReciprocalSumsEq.slope q * (log t ^ 2 / t))
            - (log t - 1) * (trollopeDelangeFluctuation q (log t / log q) / t)
            - (log t - 1) * (digitSumRemainder q t / t ^ 2)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        have ht1 : (1 : ℝ) ≤ t := (Set.uIcc_of_le hx ▸ ht).1
        have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans_le ht1)
        rw [digitSumReciprocalSumsEq.partialSum_eq q hq ht1]
        field_simp
        ring
      rw [hcongr, intervalIntegral.integral_sub ((hM1.sub hM2).sub hF) hJ,
        intervalIntegral.integral_sub (hM1.sub hM2) hF,
        intervalIntegral.integral_sub hM1 hM2, hM1eval, hM2eval, hFeval, hJeval]
    rw [hsum, hInt, digitSumReciprocalSumsEq.partialSum_eq q hq hx]
    simp only [digitSumReciprocalSumsEq.slope]
    field_simp
    ring

end

end MetaMathlibExt
