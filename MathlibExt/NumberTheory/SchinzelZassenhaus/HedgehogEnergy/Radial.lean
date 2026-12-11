/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Radial measures dominated by Lebesgue measure

For finite measures `ν, ν'` on `[0, R]` dominated by a multiple of Lebesgue measure we prove the
integrability facts needed for logarithmic energies, the angular expansion
`-log |x e^{ia} - y e^{ib}| = -log max(x, y) + ∑ (min/max)^n cos (n (a - b)) / n` integrated
against `ν ⊗ ν'`, and the lower bound for the energy of the `m`-fold symmetrization, which comes
from the segment bound applied to the push-forward by `x ↦ x ^ m`.
-/

/-! ### Logarithmic energy on a segment

A finite measure on `[0, L]` with no mass on the diagonal has logarithmic energy at least
`(mass)² log (4 / L)`. The proof lifts the measure to the unit circle by `u = L (1 + cos φ) / 2`,
which turns `-log |u - v|` into `log (4 / L)` plus two copies of the circle kernel
`-log |1 - e^{i t}| = ∑ cos (n t) / n`, whose energy is nonnegative (Abel summation, `q → 1`).
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy


open Complex in
/-- The Taylor series of `-log |1 - q e^{i α}|` for `0 ≤ q < 1`. -/
private theorem hasSum_neg_log_norm_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (α : ℝ) :
    HasSum (fun n : ℕ => q ^ (n + 1) * Real.cos ((n + 1) * α) / (n + 1))
      (-Real.log ‖1 - (q : ℂ) * exp (α * I)‖) := by
  have hz : ‖(q : ℂ) * exp (α * I)‖ < 1 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hq0]
    exact hq1
  have h := Complex.hasSum_re (hasSum_taylorSeries_neg_log' hz)
  rw [neg_re, log_re] at h
  convert h using 1
  funext n
  rw [mul_pow, ← Complex.exp_nat_mul]
  have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.div_natCast_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have : (↑(n + 1 : ℕ) * (↑α * I)) = ((((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]
  push_cast; ring

open Complex in
/-- The kernel `-log |1 - q e^{i t}|`. -/
private noncomputable def kerQ (q t : ℝ) : ℝ := -Real.log ‖1 - (q : ℂ) * exp (t * I)‖

open Complex in
private theorem hasSum_kerQ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (t : ℝ) :
    HasSum (fun n : ℕ => q ^ (n + 1) * Real.cos ((n + 1) * t) / (n + 1)) (kerQ q t) :=
  hasSum_neg_log_norm_one_sub hq0 hq1 t

private theorem hasSum_kerQ_add {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => 2 * q ^ (n + 1) / (n + 1) *
      (Real.cos ((n + 1) * a) * Real.cos ((n + 1) * b))) (kerQ q (a - b) + kerQ q (a + b)) := by
  convert (hasSum_kerQ hq0 hq1 (a - b)).add (hasSum_kerQ hq0 hq1 (a + b)) using 1
  funext n
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

open MeasureTheory in
private theorem integral_kerQ_add_nonneg {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {φ : X → ℝ} (hφ : Measurable φ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ ∫ p, (kerQ q (φ p.1 - φ p.2) + kerQ q (φ p.1 + φ p.2)) ∂(ρ.prod ρ) := by
  have hb : Summable (fun n : ℕ => 2 * q ^ (n + 1) / ((n : ℝ) + 1)) := by
    have := (Real.hasSum_pow_div_log_of_abs_lt_one (x := q) (by rw [abs_of_nonneg hq0]; exact hq1))
    simpa [mul_div_assoc] using this.summable.mul_left 2
  have hs := hasSum_integral_of_dominated_convergence (μ := ρ.prod ρ)
    (F := fun (n : ℕ) (p : X × X) => 2 * q ^ (n + 1) / ((n : ℝ) + 1) *
      (Real.cos ((n + 1) * φ p.1) * Real.cos ((n + 1) * φ p.2)))
    (f := fun p => kerQ q (φ p.1 - φ p.2) + kerQ q (φ p.1 + φ p.2))
    (fun n _ => 2 * q ^ (n + 1) / ((n : ℝ) + 1)) ?_ ?_ ?_ ?_ ?_
  · refine hs.nonneg fun n => ?_
    rw [integral_const_mul,
      integral_prod_mul (f := fun x => Real.cos ((n + 1) * φ x))
        (g := fun x => Real.cos ((n + 1) * φ x))]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  · intro n
    have h1 : Measurable fun p : X × X => φ p.1 := hφ.comp measurable_fst
    have h2 : Measurable fun p : X × X => φ p.2 := hφ.comp measurable_snd
    exact (measurable_const.mul (((measurable_const.mul h1).cos).mul
      ((measurable_const.mul h2).cos))).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * q ^ (n + 1) / ((n : ℝ) + 1))]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one
  · exact Filter.Eventually.of_forall fun _ => hb
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun p => hasSum_kerQ_add hq0 hq1 _ _

open Complex in
private theorem abs_kerQ_le {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) {t : ℝ} (ht : exp (t * I) ≠ 1) :
    |kerQ q t| ≤ |kerQ 1 t| + Real.log 2 := by
  set z := exp (t * I) with hz
  have hz1 : ‖z‖ = 1 := norm_exp_ofReal_mul_I t
  have hre : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz1, Complex.normSq_apply] at this
    nlinarith
  have hB : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ht))
  have hA2 : q * ‖1 - z‖ ^ 2 ≤ ‖1 - (q : ℂ) * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im]
    nlinarith [sq_nonneg (1 - q)]
  have hAle : ‖1 - (q : ℂ) * z‖ ≤ 2 := by
    calc ‖1 - (q : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) * z‖ := norm_sub_le _ _
      _ = 1 + q := by
        rw [norm_mul, hz1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        simp
      _ ≤ 2 := by linarith
  have hA : 0 < ‖1 - (q : ℂ) * z‖ := by
    have : 0 < q * ‖1 - z‖ ^ 2 := by positivity
    have := this.trans_le hA2
    exact (norm_nonneg _).lt_of_ne (fun h => by rw [← h] at this; simp at this)
  have hlog1 : Real.log ‖1 - (q : ℂ) * z‖ ≤ Real.log 2 := Real.log_le_log hA hAle
  have hlog2 : Real.log ‖1 - z‖ - Real.log 2 / 2 ≤ Real.log ‖1 - (q : ℂ) * z‖ := by
    have h : ‖1 - z‖ ^ 2 / 2 ≤ ‖1 - (q : ℂ) * z‖ ^ 2 := by
      calc ‖1 - z‖ ^ 2 / 2 = (1 / 2) * ‖1 - z‖ ^ 2 := by ring
        _ ≤ q * ‖1 - z‖ ^ 2 := by gcongr
        _ ≤ _ := hA2
    have := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold kerQ
  rw [← hz]
  simp only [Complex.ofReal_one, one_mul]
  rw [abs_neg, abs_neg]
  rcases le_total 0 (Real.log ‖1 - (q : ℂ) * z‖) with h | h
  · rw [abs_of_nonneg h]; linarith [abs_nonneg (Real.log ‖1 - z‖)]
  · rw [abs_of_nonpos h]; linarith [neg_abs_le (Real.log ‖1 - z‖)]

open Complex in
private theorem tendsto_kerQ {t : ℝ} (ht : exp (t * I) ≠ 1) :
    Filter.Tendsto (fun j : ℕ => kerQ (1 - 1 / ((j : ℝ) + 2)) t) Filter.atTop
      (nhds (kerQ 1 t)) := by
  have hq : Filter.Tendsto (fun j : ℕ => (1 : ℝ) - 1 / ((j : ℝ) + 2)) Filter.atTop (nhds 1) := by
    have : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) Filter.atTop (nhds 0) := by
      exact tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
  have hc : ContinuousAt (fun q : ℝ => kerQ q t) 1 := by
    unfold kerQ
    refine ContinuousAt.neg (ContinuousAt.log ?_ ?_)
    · fun_prop
    · simp only [Complex.ofReal_one, one_mul]
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ht))).ne'
  exact hc.tendsto.comp hq

open MeasureTheory Complex in
private theorem integral_kerQ_one_add_nonneg {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {φ : X → ℝ} (hφ : Measurable φ)
    (h1 : Integrable (fun p : X × X => kerQ 1 (φ p.1 - φ p.2)) (ρ.prod ρ))
    (h2 : Integrable (fun p : X × X => kerQ 1 (φ p.1 + φ p.2)) (ρ.prod ρ))
    (hne : ∀ᵐ p ∂(ρ.prod ρ), exp ((φ p.1 - φ p.2 : ℝ) * I) ≠ 1 ∧
      exp ((φ p.1 + φ p.2 : ℝ) * I) ≠ 1) :
    0 ≤ ∫ p, (kerQ 1 (φ p.1 - φ p.2) + kerQ 1 (φ p.1 + φ p.2)) ∂(ρ.prod ρ) := by
  set q : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2) with hqdef
  have hq0 : ∀ j, 1 / 2 ≤ q j := by
    intro j
    simp only [hqdef]
    have : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := by
      gcongr
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith
  have hq1 : ∀ j, q j < 1 := by
    intro j
    simp only [hqdef]
    have : 0 < 1 / ((j : ℝ) + 2) := by positivity
    linarith
  have hmeas : ∀ (s : ℝ),
      Measurable fun p : X × X => kerQ s (φ p.1 - φ p.2) + kerQ s (φ p.1 + φ p.2) := by
    intro s
    unfold kerQ
    have h1 : Measurable fun p : X × X => φ p.1 := hφ.comp measurable_fst
    have h2 : Measurable fun p : X × X => φ p.2 := hφ.comp measurable_snd
    fun_prop
  have hlim := tendsto_integral_of_dominated_convergence (μ := ρ.prod ρ)
    (F := fun (j : ℕ) (p : X × X) => kerQ (q j) (φ p.1 - φ p.2) + kerQ (q j) (φ p.1 + φ p.2))
    (f := fun p => kerQ 1 (φ p.1 - φ p.2) + kerQ 1 (φ p.1 + φ p.2))
    (fun p => |kerQ 1 (φ p.1 - φ p.2)| + |kerQ 1 (φ p.1 + φ p.2)| + 2 * Real.log 2)
    (fun j => (hmeas (q j)).aestronglyMeasurable)
    ((h1.abs.add h2.abs).add (integrable_const _)) ?_ ?_
  · refine ge_of_tendsto' hlim fun j => ?_
    exact integral_kerQ_add_nonneg ρ hφ (by linarith [hq0 j]) (hq1 j)
  · intro j
    filter_upwards [hne] with p hp
    rw [Real.norm_eq_abs]
    have := abs_kerQ_le (hq0 j) (hq1 j).le hp.1
    have := abs_kerQ_le (hq0 j) (hq1 j).le hp.2
    calc _ ≤ |kerQ (q j) (φ p.1 - φ p.2)| + |kerQ (q j) (φ p.1 + φ p.2)| := abs_add_le _ _
      _ ≤ _ := by linarith
  · filter_upwards [hne] with p hp
    exact (tendsto_kerQ hp.1).add (tendsto_kerQ hp.2)

open Complex in
private theorem norm_one_sub_exp (t : ℝ) : ‖1 - exp (t * I)‖ = |2 * Real.sin (t / 2)| := by
  rw [norm_sub_rev, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

open Complex in
private theorem abs_sub_eq_arccos {L u v : ℝ} (hL : 0 < L) (hu : u ∈ Set.Icc 0 L)
    (hv : v ∈ Set.Icc 0 L) :
    |u - v| = L / 4 *
      (‖1 - exp ((Real.arccos (2 * u / L - 1) - Real.arccos (2 * v / L - 1) : ℝ) * I)‖ *
       ‖1 - exp ((Real.arccos (2 * u / L - 1) + Real.arccos (2 * v / L - 1) : ℝ) * I)‖) := by
  set a := Real.arccos (2 * u / L - 1)
  set b := Real.arccos (2 * v / L - 1)
  have hcu : Real.cos a = 2 * u / L - 1 := by
    apply Real.cos_arccos
    · have : 0 ≤ 2 * u / L := by have := hu.1; positivity
      linarith
    · have : 2 * u / L ≤ 2 := by rw [div_le_iff₀ hL]; linarith [hu.2]
      linarith
  have hcv : Real.cos b = 2 * v / L - 1 := by
    apply Real.cos_arccos
    · have : 0 ≤ 2 * v / L := by have := hv.1; positivity
      linarith
    · have : 2 * v / L ≤ 2 := by rw [div_le_iff₀ hL]; linarith [hv.2]
      linarith
  have huv : u - v = L / 2 * (Real.cos a - Real.cos b) := by
    rw [hcu, hcv]; field_simp; ring
  rw [huv, Real.cos_sub_cos, norm_one_sub_exp, norm_one_sub_exp, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L / 2)]
  norm_num
  ring

open Complex in
private theorem neg_log_two_le_kerQ_one (t : ℝ) : -Real.log 2 ≤ kerQ 1 t := by
  unfold kerQ
  simp only [Complex.ofReal_one, one_mul]
  rcases eq_or_lt_of_le (norm_nonneg (1 - exp (t * I))) with h | h
  · rw [← h]; simp [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · have : ‖1 - exp (t * I)‖ ≤ 2 := by
      rw [norm_one_sub_exp, abs_mul, abs_two]
      nlinarith [Real.abs_sin_le_one (t / 2)]
    linarith [Real.log_le_log h this]

open MeasureTheory Complex in
/-- **Energy of a measure on a segment.** Let `ρ` be a finite measure, `f` measurable with
`f ∈ [0, L]` `ρ`-almost everywhere, `L > 0`, `f x ≠ f y` for `ρ ⊗ ρ`-almost every `(x, y)`, and
`(x, y) ↦ log |f x - f y|` integrable for `ρ ⊗ ρ`. Then
`ρ(X)² log (4 / L) ≤ ∫∫ -log |f x - f y| dρ(x) dρ(y)`. -/
private theorem log_four_div_le_energy {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {f : X → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L)
    (hfL : ∀ᵐ x ∂ρ, f x ∈ Set.Icc 0 L) (hdiag : ∀ᵐ p ∂(ρ.prod ρ), f p.1 ≠ f p.2)
    (hint : Integrable (fun p : X × X => Real.log |f p.1 - f p.2|) (ρ.prod ρ)) :
    (ρ Set.univ).toReal ^ 2 * Real.log (4 / L) ≤
      ∫ p, -Real.log |f p.1 - f p.2| ∂(ρ.prod ρ) := by
  set φ : X → ℝ := fun x => Real.arccos (2 * f x / L - 1) with hφdef
  have hφ : Measurable φ := by
    have := Real.continuous_arccos.measurable
    exact this.comp ((measurable_const.mul hf).div_const _ |>.sub_const _)
  set g1 : X × X → ℝ := fun p => kerQ 1 (φ p.1 - φ p.2)
  set g2 : X × X → ℝ := fun p => kerQ 1 (φ p.1 + φ p.2)
  have hfL1 : ∀ᵐ p ∂(ρ.prod ρ), f p.1 ∈ Set.Icc 0 L :=
    Measure.quasiMeasurePreserving_fst.ae hfL
  have hfL2 : ∀ᵐ p ∂(ρ.prod ρ), f p.2 ∈ Set.Icc 0 L :=
    Measure.quasiMeasurePreserving_snd.ae hfL
  have key : ∀ᵐ p ∂(ρ.prod ρ), -Real.log |f p.1 - f p.2| = Real.log (4 / L) + (g1 p + g2 p)
      ∧ exp ((φ p.1 - φ p.2 : ℝ) * I) ≠ 1 ∧ exp ((φ p.1 + φ p.2 : ℝ) * I) ≠ 1 := by
    filter_upwards [hfL1, hfL2, hdiag] with p h1 h2 h3
    have he := abs_sub_eq_arccos hL h1 h2
    have hpos : |f p.1 - f p.2| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h3)
    rw [he] at hpos
    have hpos' : L / 4 * (‖1 - exp ((φ p.1 - φ p.2 : ℝ) * I)‖ *
        ‖1 - exp ((φ p.1 + φ p.2 : ℝ) * I)‖) ≠ 0 := hpos
    have hA : ‖1 - exp ((φ p.1 - φ p.2 : ℝ) * I)‖ ≠ 0 := fun h => hpos' (by rw [h]; simp)
    have hB : ‖1 - exp ((φ p.1 + φ p.2 : ℝ) * I)‖ ≠ 0 := fun h => hpos' (by rw [h]; simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [he, Real.log_mul (by positivity) (mul_ne_zero hA hB), Real.log_mul hA hB,
        Real.log_div (by norm_num) hL.ne', Real.log_div hL.ne' (by norm_num)]
      simp only [g1, g2, kerQ, Complex.ofReal_one, one_mul]
      ring
    · intro h; apply hA; rw [h]; simp
    · intro h; apply hB; rw [h]; simp
  have hsum : Integrable (fun p => g1 p + g2 p) (ρ.prod ρ) := by
    have : Integrable (fun p : X × X => -Real.log |f p.1 - f p.2| - Real.log (4 / L))
        (ρ.prod ρ) := hint.neg.sub (integrable_const _)
    refine this.congr ?_
    filter_upwards [key] with p hp
    rw [hp.1]; ring
  have hmeas : ∀ (s : ℝ) (σ : ℝ), Measurable fun p : X × X => kerQ s (φ p.1 + σ * φ p.2) := by
    intro s σ
    unfold kerQ
    have h1 : Measurable fun p : X × X => φ p.1 := hφ.comp measurable_fst
    have h2 : Measurable fun p : X × X => φ p.2 := hφ.comp measurable_snd
    fun_prop
  have hg1m : Measurable g1 := by simpa [g1, sub_eq_add_neg] using hmeas 1 (-1)
  have hg2m : Measurable g2 := by simpa [g2] using hmeas 1 1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hg1 : Integrable g1 (ρ.prod ρ) := by
    have : Integrable (fun p => g1 p + Real.log 2) (ρ.prod ρ) := by
      refine (hsum.add (integrable_const (2 * Real.log 2))).mono'
        (hg1m.add measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      have := neg_log_two_le_kerQ_one (φ p.1 - φ p.2)
      have := neg_log_two_le_kerQ_one (φ p.1 + φ p.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [g1]; linarith)]
      simp only [Pi.add_apply, g1, g2]; linarith
    convert this.sub (integrable_const (Real.log 2)) using 1
    funext p; simp
  have hg2 : Integrable g2 (ρ.prod ρ) := by
    convert hsum.sub hg1 using 1
    funext p; simp
  have hnn := integral_kerQ_one_add_nonneg ρ hφ hg1 hg2
    (by filter_upwards [key] with p hp using hp.2)
  rw [integral_congr_ae (key.mono fun p hp => hp.1), integral_add (integrable_const _) hsum,
    integral_const]
  have : (ρ.prod ρ).real Set.univ = (ρ Set.univ).toReal ^ 2 := by
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]; ring
  rw [this, smul_eq_mul]
  linarith

end MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy


open MeasureTheory ENNReal

/-- $\nu$ has density at most $C$ on $[0, R]$: $\nu \le C \cdot \lambda_{[0, R]}$, where
$\lambda_{[0, R]}$ is Lebesgue measure restricted to $[0, R]$ and $C \in [0, \infty]$. -/
def BddDensity (C : ℝ≥0∞) (R : ℝ) (ν : Measure ℝ) : Prop :=
  ν ≤ C • volume.restrict (Set.Icc 0 R)

variable {C : ℝ≥0∞} {R : ℝ} {ν ν' : Measure ℝ}

/-- A measure bounded by $C \ne \infty$ times Lebesgue measure restricted to $[0, R]$ is finite. -/
theorem BddDensity.isFiniteMeasure (h : BddDensity C R ν) (hC : C ≠ ⊤) : IsFiniteMeasure ν := by
  refine ⟨(h Set.univ).trans_lt ?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul, Real.volume_Icc]
  exact ENNReal.mul_lt_top hC.lt_top ofReal_lt_top

private theorem BddDensity.absolutelyContinuous (h : BddDensity C R ν) : ν ≪ volume := by
  intro s hs
  refine le_antisymm ((h s).trans ?_) bot_le
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have : volume.restrict (Set.Icc 0 R) s = 0 :=
    le_antisymm ((Measure.restrict_le_self s).trans hs.le) bot_le
  rw [this, mul_zero]

private theorem BddDensity.ae_mem (h : BddDensity C R ν) : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R := by
  rw [ae_iff]
  refine le_antisymm ((h _).trans ?_) bot_le
  have : volume.restrict (Set.Icc 0 R) {a | a ∉ Set.Icc 0 R} = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc,
      show {a | a ∉ Set.Icc 0 R} = (Set.Icc 0 R)ᶜ from rfl, Set.compl_inter_self, measure_empty]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, this, mul_zero, le_refl]

private theorem volume_prod_volume_diagonal : (volume.prod volume) (Set.diagonal ℝ) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have : ∀ x : ℝ, Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
    intro x; ext y; simp [Set.diagonal, eq_comm]
  simp [this]

/-- If $\nu$ and $\nu'$ are bounded by $C$ times Lebesgue measure restricted to $[0, R]$, then
$(\nu \otimes \nu')$-almost every $(x, y)$ has $x, y \in (0, R]$ and $x \ne y$. -/
theorem BddDensity.ae_prod_mem_Ioc_and_ne (h : BddDensity C R ν) (h' : BddDensity C R ν') :
    ∀ᵐ p ∂(ν.prod ν'), p.1 ∈ Set.Ioc 0 R ∧ p.2 ∈ Set.Ioc 0 R ∧ p.1 ≠ p.2 := by
  have hac : ν.prod ν' ≪ volume.prod volume := h.absolutelyContinuous.prod h'.absolutelyContinuous
  have h1 : ∀ᵐ p ∂(ν.prod ν'), p.1 ∈ Set.Icc 0 R := Measure.quasiMeasurePreserving_fst.ae h.ae_mem
  have h2 : ∀ᵐ p ∂(ν.prod ν'), p.2 ∈ Set.Icc 0 R :=
    Measure.quasiMeasurePreserving_snd.ae h'.ae_mem
  have h01 : ∀ᵐ x ∂ν, x ≠ 0 := by
    rw [ae_iff]; simpa using h.absolutelyContinuous (Real.volume_singleton (a := 0))
  have h02 : ∀ᵐ x ∂ν', x ≠ 0 := by
    rw [ae_iff]; simpa using h'.absolutelyContinuous (Real.volume_singleton (a := 0))
  have h3 : ∀ᵐ p ∂(ν.prod ν'), p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h01
  have h4 : ∀ᵐ p ∂(ν.prod ν'), p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h02
  have h5 : ∀ᵐ p ∂(ν.prod ν'), p.1 ≠ p.2 := by
    rw [ae_iff]
    exact hac (by simpa [Set.diagonal] using volume_prod_volume_diagonal)
  filter_upwards [h1, h2, h3, h4, h5] with p a1 a2 a3 a4 a5
  exact ⟨⟨lt_of_le_of_ne a1.1 (Ne.symm a3), a1.2⟩, ⟨lt_of_le_of_ne a2.1 (Ne.symm a4), a2.2⟩, a5⟩

open MeasureTheory ENNReal

private theorem integrable_sub_restrict {R : ℝ} {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : IntegrableOn g (Set.Icc (-R) R)) :
    Integrable (fun p : ℝ × ℝ => g (p.1 - p.2))
      ((volume.restrict (Set.Icc 0 R)).prod (volume.restrict (Set.Icc 0 R))) := by
  refine ⟨(hgm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable, ?_⟩
  set B : ℝ≥0∞ := ∫⁻ t in Set.Icc (-R) R, ‖g t‖ₑ with hB
  have hBt : B < ⊤ := hg.2
  have hinner : ∀ x ∈ Set.Icc 0 R, ∫⁻ y in Set.Icc 0 R, ‖g (x - y)‖ₑ ≤ B := by
    intro x hx
    calc ∫⁻ y in Set.Icc 0 R, ‖g (x - y)‖ₑ
        ≤ ∫⁻ y in Set.Icc 0 R, (Set.Icc (-R) R).indicator (fun t => ‖g t‖ₑ) (x - y) := by
          refine setLIntegral_mono ?_ fun y hy => ?_
          · exact ((hgm.eNorm).indicator measurableSet_Icc).comp
              (measurable_const.sub measurable_id)
          · rw [Set.indicator_of_mem]
            constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      _ ≤ ∫⁻ y, (Set.Icc (-R) R).indicator (fun t => ‖g t‖ₑ) (x - y) :=
          setLIntegral_le_lintegral _ _
      _ = B := by
        rw [lintegral_sub_left_eq_self (fun t => (Set.Icc (-R) R).indicator (fun t => ‖g t‖ₑ) t) x,
          lintegral_indicator measurableSet_Icc]
  rw [HasFiniteIntegral, lintegral_prod (fun p : ℝ × ℝ => ‖g (p.1 - p.2)‖ₑ)
    ((hgm.comp (measurable_fst.sub measurable_snd)).eNorm.aemeasurable)]
  calc ∫⁻ x in Set.Icc 0 R, ∫⁻ y in Set.Icc 0 R, ‖g (x - y)‖ₑ
      ≤ ∫⁻ x in Set.Icc 0 R, B := by
        refine setLIntegral_mono measurable_const fun x hx => hinner x hx
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top hBt ofReal_lt_top

variable {C : ℝ≥0∞} {R : ℝ} {ν ν' : Measure ℝ}

private theorem BddDensity.integrable_sub (h : BddDensity C R ν) (h' : BddDensity C R ν')
    (hC : C ≠ ⊤) {g : ℝ → ℝ}
    (hgm : Measurable g) (hg : IntegrableOn g (Set.Icc (-R) R)) :
    Integrable (fun p : ℝ × ℝ => g (p.1 - p.2)) (ν.prod ν') := by
  have := ((integrable_sub_restrict hgm hg).smul_measure hC).smul_measure hC
  rw [← Measure.prod_smul_right, ← Measure.prod_smul_left] at this
  exact this.mono_measure (Measure.prod_mono h h')

private theorem BddDensity.integrable (h : BddDensity C R ν) (hC : C ≠ ⊤) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc 0 R)) : Integrable g ν :=
  (hg.smul_measure hC).mono_measure h

private theorem integrableOn_log_abs (a b : ℝ) :
    IntegrableOn (fun t => Real.log |t|) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · have := (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).def'
    rw [Set.uIoc_of_le hab, ← integrableOn_Icc_iff_integrableOn_Ioc] at this
    simpa [Real.log_abs] using this
  · rw [Set.Icc_eq_empty hab]
    simp

open Complex in
private theorem hasSum_log_norm_aux {x y : ℝ} (hy : 0 < y) (hyx : y < x) (a b : ℝ) :
    HasSum (fun n : ℕ => (y / x) ^ (n + 1) * Real.cos ((n + 1) * (a - b)) / (n + 1))
      (-Real.log ‖(x : ℂ) * exp (a * I) - (y : ℂ) * exp (b * I)‖ + Real.log x) := by
  have hx : 0 < x := hy.trans hyx
  have hq0 : 0 ≤ y / x := by positivity
  have hq1 : y / x < 1 := (div_lt_one hx).mpr hyx
  have h := hasSum_neg_log_norm_one_sub hq0 hq1 (b - a)
  have hfac : (x : ℂ) * exp (a * I) - (y : ℂ) * exp (b * I) =
      (x : ℂ) * exp (a * I) * (1 - ((y / x : ℝ) : ℂ) * exp (((b - a : ℝ) : ℂ) * I)) := by
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast
    rw [mul_sub, mul_one]
    congr 1
    rw [show ((b : ℂ) - a) * I = b * I - a * I by ring, Complex.exp_sub]
    field_simp
  rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    norm_exp_ofReal_mul_I, mul_one,
    Real.log_mul hx.ne' (by
      intro h0
      rw [norm_eq_zero, sub_eq_zero] at h0
      have := congrArg (fun z : ℂ => ‖z‖) h0
      simp only [norm_one, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hq0] at this
      linarith)]
  convert h using 1
  · funext n
    rw [show ((n : ℝ) + 1) * (b - a) = -((n + 1) * (a - b)) by ring, Real.cos_neg]
  · ring

open Complex in
/-- Pointwise expansion of `-log |x e^{ia} - y e^{ib}|` for distinct positive radii. -/
private theorem hasSum_log_norm_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (a b : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-(n + 1) * |Real.log x - Real.log y|) *
        Real.cos ((n + 1) * (a - b)) / (n + 1))
      (-Real.log ‖(x : ℂ) * exp (a * I) - (y : ℂ) * exp (b * I)‖ + Real.log (max x y)) := by
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have h := hasSum_log_norm_aux hx hlt b a
    rw [norm_sub_rev, max_eq_right hlt.le]
    convert h using 1
    funext n
    rw [abs_of_neg (by linarith [Real.log_lt_log hx hlt]),
      show ((n : ℝ) + 1) * (b - a) = -((n + 1) * (a - b)) by ring, Real.cos_neg]
    congr 2
    rw [div_pow, ← Real.exp_log hx, ← Real.exp_log hy, Real.log_exp, Real.log_exp,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
    push_cast; ring_nf
  · have h := hasSum_log_norm_aux hy hlt a b
    rw [max_eq_left hlt.le]
    convert h using 1
    funext n
    rw [abs_of_pos (by linarith [Real.log_lt_log hy hlt])]
    congr 2
    rw [div_pow, ← Real.exp_log hx, ← Real.exp_log hy, Real.log_exp, Real.log_exp,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
    push_cast; ring_nf

private theorem exp_neg_abs_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp (-|Real.log x - Real.log y|) = min x y / max x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith [Real.log_le_log hx h]),
      neg_neg, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith [Real.log_le_log hy h]),
      neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]

private theorem neg_log_one_sub_exp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    -Real.log (1 - Real.exp (-|Real.log x - Real.log y|)) =
      Real.log (max x y) - Real.log |x - y| := by
  rw [exp_neg_abs_log_sub hx hy]
  have hm : 0 < max x y := lt_max_of_lt_left hx
  have : 1 - min x y / max x y = |x - y| / max x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; field_simp; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]; field_simp
  rw [this, Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hxy)) hm.ne']
  ring

private theorem hasSum_exp_div {t : ℝ} (ht : 0 < t) (c : ℝ) (hc : 0 < c) :
    HasSum (fun n : ℕ => Real.exp (-(n + 1) * (c * t)) / (n + 1))
      (-Real.log (1 - Real.exp (-(c * t)))) := by
  have h0 : 0 ≤ Real.exp (-(c * t)) := (Real.exp_pos _).le
  have h1 : Real.exp (-(c * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  convert Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-(c * t))) (by
    rwa [abs_of_nonneg h0]) using 1
  funext n
  rw [← Real.exp_nat_mul]
  push_cast; ring_nf

open MeasureTheory ENNReal

/-- The radial kernel $\operatorname{radialKernel}_c(x, y) = e^{-c \lvert \log x - \log y \rvert}$.
-/
noncomputable def radialKernel (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-c * |Real.log p.1 - Real.log p.2|)

/-- `radialKernel c` is measurable. -/
theorem measurable_radialKernel (c : ℝ) : Measurable (radialKernel c) := by
  unfold radialKernel; fun_prop

/-- `radialKernel c` is nonnegative. -/
theorem radialKernel_nonneg (c : ℝ) (p : ℝ × ℝ) : 0 ≤ radialKernel c p := (Real.exp_pos _).le

/-- For $c \ge 0$, `radialKernel c` is at most $1$. -/
theorem radialKernel_le_one {c : ℝ} (hc : 0 ≤ c) (p : ℝ × ℝ) : radialKernel c p ≤ 1 := by
  unfold radialKernel
  exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (Real.log p.1 - Real.log p.2)])

variable {C : ℝ≥0∞} {R : ℝ} {ν ν' : Measure ℝ}

/-- If $\nu$ and $\nu'$ are bounded by $C \ne \infty$ times Lebesgue measure restricted to
$[0, R]$, then $(x, y) \mapsto \log \lvert x - y \rvert$ is $(\nu \otimes \nu')$-integrable. -/
theorem BddDensity.integrable_log_abs_sub (h : BddDensity C R ν) (h' : BddDensity C R ν')
    (hC : C ≠ ⊤) :
    Integrable (fun p : ℝ × ℝ => Real.log |p.1 - p.2|) (ν.prod ν') :=
  h.integrable_sub h' hC (g := fun t => Real.log |t|) (by fun_prop) (integrableOn_log_abs _ _)

private theorem BddDensity.integrable_log (h : BddDensity C R ν)
    (hC : C ≠ ⊤) : Integrable Real.log ν :=
  h.integrable hC (by simpa [Real.log_abs] using integrableOn_log_abs 0 R)

/-- If $\nu$ and $\nu'$ are bounded by $C \ne \infty$ times Lebesgue measure restricted to
$[0, R]$, then $(x, y) \mapsto \log \max(x, y)$ is $(\nu \otimes \nu')$-integrable. -/
theorem BddDensity.integrable_log_max (h : BddDensity C R ν) (h' : BddDensity C R ν') (hC : C ≠ ⊤) :
    Integrable (fun p : ℝ × ℝ => Real.log (max p.1 p.2)) (ν.prod ν') := by
  have := h.isFiniteMeasure hC
  have := h'.isFiniteMeasure hC
  have hb : Integrable (fun p : ℝ × ℝ => |Real.log p.1| + |Real.log p.2|) (ν.prod ν') :=
    ((h.integrable_log hC).abs.comp_fst ν').add ((h'.integrable_log hC).abs.comp_snd ν)
  refine hb.mono' ((measurable_fst.max measurable_snd).log.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  rcases max_choice p.1 p.2 with hm | hm <;> rw [hm] <;>
    linarith [abs_nonneg (Real.log p.1), abs_nonneg (Real.log p.2)]

private theorem BddDensity.integrable_neg_log_one_sub (h : BddDensity C R ν)
    (h' : BddDensity C R ν')
    (hC : C ≠ ⊤) : Integrable (fun p : ℝ × ℝ => -Real.log (1 - radialKernel 1 p)) (ν.prod ν') := by
  refine ((h.integrable_log_max h' hC).sub (h.integrable_log_abs_sub h' hC)).congr ?_
  filter_upwards [h.ae_prod_mem_Ioc_and_ne h'] with p hp
  simp only [Pi.sub_apply, radialKernel, neg_mul, one_mul]
  rw [neg_log_one_sub_exp hp.1.1 hp.2.1.1 hp.2.2]

/-- **Angular expansion of the pair energy.** If $\nu$ and $\nu'$ are bounded by $C \ne \infty$
times Lebesgue measure restricted to $[0, R]$ and $a, b \in \mathbb{R}$, then the series
$\sum_{n \ge 1} \frac{\cos(n(a - b))}{n} \int \operatorname{radialKernel}_n \, d(\nu \otimes \nu')$
converges to
$\int \bigl(-\log \lvert x e^{ia} - y e^{ib} \rvert + \log \max(x, y)\bigr) \, d(\nu \otimes
\nu')(x, y)$. -/
theorem BddDensity.hasSum_cos_mul_integral_radialKernel (h : BddDensity C R ν)
    (h' : BddDensity C R ν') (hC : C ≠ ⊤) (a b : ℝ) :
    HasSum (fun n : ℕ => Real.cos ((n + 1) * (a - b)) / (n + 1) *
        ∫ p, radialKernel (n + 1) p ∂(ν.prod ν'))
      (∫ p, (-Real.log ‖(p.1 : ℂ) * Complex.exp (a * Complex.I) -
        (p.2 : ℂ) * Complex.exp (b * Complex.I)‖ + Real.log (max p.1 p.2)) ∂(ν.prod ν')) := by
  have := h.isFiniteMeasure hC
  have := h'.isFiniteMeasure hC
  have hK := h.integrable_neg_log_one_sub h' hC
  have hs := hasSum_integral_of_dominated_convergence (μ := ν.prod ν')
    (F := fun (n : ℕ) p => Real.cos ((n + 1) * (a - b)) / (n + 1) * radialKernel (n + 1) p)
    (f := fun p => -Real.log ‖(p.1 : ℂ) * Complex.exp (a * Complex.I) -
        (p.2 : ℂ) * Complex.exp (b * Complex.I)‖ + Real.log (max p.1 p.2))
    (fun n p => radialKernel (n + 1) p / (n + 1)) ?_ ?_ ?_ ?_ ?_
  · simpa only [integral_const_mul] using hs
  · intro n
    exact (measurable_const.mul (measurable_radialKernel _)).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialKernel_nonneg _ _), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_mul_eq_mul_div]
    gcongr
    exact mul_le_of_le_one_left (radialKernel_nonneg _ _) (Real.abs_cos_le_one _)
  · filter_upwards [h.ae_prod_mem_Ioc_and_ne h'] with p hp
    have ht : 0 < |Real.log p.1 - Real.log p.2| := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun he => hp.2.2 ?_)
      exact Real.log_injOn_pos hp.1.1 hp.2.1.1 he
    have := hasSum_exp_div ht 1 one_pos
    simp only [one_mul] at this
    exact this.summable.congr fun n => by simp [radialKernel]
  · refine hK.congr ?_
    filter_upwards [h.ae_prod_mem_Ioc_and_ne h'] with p hp
    have ht : 0 < |Real.log p.1 - Real.log p.2| := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun he => hp.2.2 ?_)
      exact Real.log_injOn_pos hp.1.1 hp.2.1.1 he
    have := hasSum_exp_div ht 1 one_pos
    simp only [one_mul] at this
    rw [show (fun n : ℕ => radialKernel (n + 1) p / (n + 1)) = fun n : ℕ =>
      Real.exp (-(n + 1) * |Real.log p.1 - Real.log p.2|) / (n + 1) from rfl, this.tsum_eq]
    simp [radialKernel]
  · filter_upwards [h.ae_prod_mem_Ioc_and_ne h'] with p hp
    have := hasSum_log_norm_sub hp.1.1 hp.2.1.1 hp.2.2 a b
    convert this using 1
    funext n
    simp only [radialKernel]; ring

open MeasureTheory ENNReal

private theorem radialKernel_mul_eq_pow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    radialKernel m (x, y) = (min x y / max x y) ^ m := by
  rw [← exp_neg_abs_log_sub hx hy, ← Real.exp_nat_mul]
  simp only [radialKernel]; ring_nf

private theorem neg_log_max_add_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) {m : ℕ}
    (hm : 0 < m) :
    -Real.log (max x y) + (-Real.log (1 - radialKernel m (x, y))) / m =
      (-Real.log |x ^ m - y ^ m|) / m := by
  rw [radialKernel_mul_eq_pow hx hy]
  have hM : 0 < max x y := lt_max_of_lt_left hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hne : x ^ m - y ^ m ≠ 0 := by
    intro h0
    apply hxy
    exact (pow_left_inj₀ hx.le hy.le hm.ne').mp (sub_eq_zero.mp h0)
  have hkey : 1 - (min x y / max x y) ^ m = |x ^ m - y ^ m| / max x y ^ m := by
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (by
        have := pow_le_pow_left₀ hx.le hle m; linarith)]
      rw [div_pow]; field_simp; ring
    · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (by
        have := pow_le_pow_left₀ hy.le hle m; linarith)]
      rw [div_pow]; field_simp
  rw [hkey, Real.log_div (abs_ne_zero.mpr hne) (pow_pos hM m).ne', Real.log_pow]
  field_simp
  ring

variable {C : ℝ≥0∞} {R : ℝ} {ν ν' : Measure ℝ}

private theorem BddDensity.integrable_neg_log_one_sub_radialKernel (h : BddDensity C R ν)
    (h' : BddDensity C R ν')
    (hC : C ≠ ⊤) {m : ℕ} (hm : 0 < m) :
    Integrable (fun p => -Real.log (1 - radialKernel m p)) (ν.prod ν') := by
  have hpos : ∀ᵐ p ∂(ν.prod ν'), 0 < |Real.log p.1 - Real.log p.2| := by
    filter_upwards [h.ae_prod_mem_Ioc_and_ne h'] with p hp
    refine abs_pos.mpr (sub_ne_zero.mpr fun he => hp.2.2 ?_)
    exact Real.log_injOn_pos hp.1.1 hp.2.1.1 he
  have hK := h.integrable_neg_log_one_sub h' hC
  refine hK.mono'
    ((measurable_const.sub (measurable_radialKernel _)).log.neg.aestronglyMeasurable) ?_
  filter_upwards [hpos] with p hp
  have h1 : radialKernel m p ≤ radialKernel 1 p := by
    unfold radialKernel
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (Real.log p.1 - Real.log p.2)])
  have h2 : radialKernel 1 p < 1 := by
    unfold radialKernel
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : 0 < 1 - radialKernel 1 p := by linarith
  have h4 : 1 - radialKernel m p ≤ 1 := by linarith [radialKernel_nonneg m p]
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    have := Real.log_nonpos (by linarith) h4; linarith)]
  have := Real.log_le_log h3 (by linarith : 1 - radialKernel 1 p ≤ 1 - radialKernel m p)
  linarith

/-- If $\nu$ and $\nu'$ are bounded by $C \ne \infty$ times Lebesgue measure restricted to
$[0, R]$ and $m$ is a positive integer, then the series
$\sum_{l \ge 1} \frac{1}{l} \int \operatorname{radialKernel}_{lm} \, d(\nu \otimes \nu')$ converges
to $\int -\log(1 - \operatorname{radialKernel}_m) \, d(\nu \otimes \nu')$. -/
theorem BddDensity.hasSum_integral_neg_log_one_sub_radialKernel (h : BddDensity C R ν)
    (h' : BddDensity C R ν') (hC : C ≠ ⊤) {m : ℕ}
    (hm : 0 < m) :
    HasSum (fun l : ℕ => (∫ p, radialKernel ((l + 1) * m) p ∂(ν.prod ν')) / (l + 1))
      (∫ p, -Real.log (1 - radialKernel m p) ∂(ν.prod ν')) := by
  have := h.isFiniteMeasure hC
  have := h'.isFiniteMeasure hC
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : ∀ᵐ p ∂(ν.prod ν'), 0 < |Real.log p.1 - Real.log p.2| := by
    filter_upwards [h.ae_prod_mem_Ioc_and_ne h'] with p hp
    refine abs_pos.mpr (sub_ne_zero.mpr fun he => hp.2.2 ?_)
    exact Real.log_injOn_pos hp.1.1 hp.2.1.1 he
  have hsum : ∀ᵐ p ∂(ν.prod ν'), HasSum (fun l : ℕ => radialKernel ((l + 1) * m) p / (l + 1))
      (-Real.log (1 - radialKernel m p)) := by
    filter_upwards [hpos] with p hp
    have := hasSum_exp_div hp m hmR
    convert this using 1
    · funext l; simp only [radialKernel]; ring_nf
    · simp only [radialKernel]; ring_nf
  have hint := h.integrable_neg_log_one_sub_radialKernel h' hC hm
  have hs := hasSum_integral_of_dominated_convergence (μ := ν.prod ν')
    (F := fun (l : ℕ) p => radialKernel ((l + 1) * m) p / (l + 1))
    (f := fun p => -Real.log (1 - radialKernel m p))
    (fun l p => radialKernel ((l + 1) * m) p / (l + 1)) ?_ ?_ ?_ ?_ hsum
  · simpa only [integral_div] using hs
  · intro l; exact ((measurable_radialKernel _).div_const _).aestronglyMeasurable
  · intro l
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (radialKernel_nonneg _ _) (by positivity))]
  · filter_upwards [hsum] with p hp using hp.summable
  · refine hint.congr ?_
    filter_upwards [hsum] with p hp using hp.tsum_eq.symm

open MeasureTheory ENNReal

variable {C : ℝ≥0∞} {R : ℝ} {ν : Measure ℝ}

/-- **Radial part of Dubinin's bound.** If $\nu$ is bounded by $C \ne \infty$ times Lebesgue
measure restricted to $[0, R]$, $R > 0$ and $m$ is a positive integer, then

$$\nu(\mathbb{R})^2 \Bigl(\frac{\log 4}{m} - \log R\Bigr) \le \int -\log \max(x, y) \, d(\nu \otimes
  \nu) + \sum_{l \ge 1} \frac{1}{lm} \int \operatorname{radialKernel}_{lm} \, d(\nu \otimes \nu).$$
-/
theorem BddDensity.symmetrized_energy_ge (h : BddDensity C R ν) (hC : C ≠ ⊤) (hR : 0 < R) {m : ℕ}
    (hm : 0 < m) :
    (ν Set.univ).toReal ^ 2 * (Real.log 4 / m - Real.log R) ≤
      ∫ p, -Real.log (max p.1 p.2) ∂(ν.prod ν) +
        ∑' l : ℕ, (∫ p, radialKernel ((l + 1) * m) p ∂(ν.prod ν)) / ((l + 1) * m) := by
  have := h.isFiniteMeasure hC
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := h.hasSum_integral_neg_log_one_sub_radialKernel h hC hm
  have hs' : HasSum (fun l : ℕ => (∫ p, radialKernel ((l + 1) * m) p ∂(ν.prod ν)) / ((l + 1) * m))
      ((∫ p, -Real.log (1 - radialKernel m p) ∂(ν.prod ν)) / m) := by
    convert hs.div_const (m : ℝ) using 1
    funext l; rw [div_div]
  rw [hs'.tsum_eq]
  have hK := h.integrable_neg_log_one_sub_radialKernel h hC hm
  have hM : Integrable (fun p : ℝ × ℝ => -Real.log (max p.1 p.2)) (ν.prod ν) :=
    (h.integrable_log_max h hC).neg
  have hid : ∀ᵐ p ∂(ν.prod ν), -Real.log (max p.1 p.2) + (-Real.log (1 - radialKernel m p)) / m =
      (-Real.log |p.1 ^ m - p.2 ^ m|) / m := by
    filter_upwards [h.ae_prod_mem_Ioc_and_ne h] with p hp
    exact neg_log_max_add_eq hp.1.1 hp.2.1.1 hp.2.2 hm
  rw [← integral_div, ← integral_add hM (hK.div_const _), integral_congr_ae hid, integral_div]
  have hint : Integrable (fun p : ℝ × ℝ => Real.log |p.1 ^ m - p.2 ^ m|) (ν.prod ν) := by
    have := ((hM.add (hK.div_const (m : ℝ))).mul_const (-(m : ℝ)))
    refine this.congr ?_
    filter_upwards [hid] with p hp
    simp only [Pi.add_apply] at hp ⊢
    rw [hp]; field_simp
  have hint2 := log_four_div_le_energy ν (f := fun x => x ^ m) (measurable_id.pow_const m)
    (L := R ^ m) (pow_pos hR m)
    (by filter_upwards [h.ae_mem] with x hx using ⟨pow_nonneg hx.1 m, pow_le_pow_left₀ hx.1 hx.2 m⟩)
    (by
      filter_upwards [h.ae_prod_mem_Ioc_and_ne h] with p hp
      intro he
      exact hp.2.2 ((pow_left_inj₀ hp.1.1.le hp.2.1.1.le hm.ne').mp he))
    hint
  rw [Real.log_div (by norm_num) (pow_pos hR m).ne', Real.log_pow] at hint2
  rw [le_div_iff₀ hmR]
  calc (ν Set.univ).toReal ^ 2 * (Real.log 4 / m - Real.log R) * m
      = (ν Set.univ).toReal ^ 2 * (Real.log 4 - m * Real.log R) := by field_simp
    _ ≤ _ := hint2

end MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy
