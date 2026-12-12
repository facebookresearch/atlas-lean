/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleImmigration
import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted birth histories up to an observation time

Conditioning on the first holding time gives a recursion for the probability of seeing exactly
`n` further births, with a factor at each birth. The integrals are over ordered birth times. The
primitive of the weight evaluates them even for discontinuous weights such as window indicators.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

private lemma integral_weight_tail_pow {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (n : ℕ) :
    ∫ x in a..b, f x * (∫ u in x..b, f u) ^ n = (∫ u in a..b, f u) ^ (n + 1) / (n + 1) := by
  let F (x : ℝ) := ∫ u in x..b, f u
  have hF : AbsolutelyContinuousOnInterval F a b := by
    have hv := (hf.absolutelyContinuousOnInterval_intervalIntegral (c := b) (by simp)).fun_neg
    exact hv.congr (fun x _ ↦ by simp [F, intervalIntegral.integral_symm b])
  have hpow (k : ℕ) : AbsolutelyContinuousOnInterval (fun x ↦ F x ^ (k + 1)) a b := by
    induction k with
    | zero => simpa using hF
    | succ k ih => simpa only [pow_succ _ (k + 1)] using ih.fun_mul hF
  have H := (hpow n).integral_deriv_eq_sub
  have hd : ∀ᵐ x : ℝ, x ∈ Set.uIcc a b → HasDerivAt F (-f x) x := by
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hx'
    simpa [F, intervalIntegral.integral_symm b] using (hx hx' b (by simp)).fun_neg
  have heq : (∫ x in a..b, deriv (fun x ↦ F x ^ (n + 1)) x) =
      -((n : ℝ) + 1) * ∫ x in a..b, f x * F x ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx hx'
    rw [((hx (uIoc_subset_uIcc hx')).fun_pow (n + 1)).deriv]
    push_cast
    ring
  rw [heq] at H
  have hb : F b = 0 := by simp [F]
  rw [hb, zero_pow (Nat.succ_ne_zero n), zero_sub] at H
  apply (eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)).mpr
  change (∫ x in a..b, f x * F x ^ n) * _ = F a ^ (n + 1)
  linarith only [H]

/-- The product of `g` over the next `n` birth times after `a`, with zero weight unless the
`n`-th time is at most `b` and the next exceeds `b`. The entries of `v` are holding times.
For `n = 0` the gap starts at `a`.

Sources: derived here from the exponential holding-time construction in da Silva, Jamshidpey
and Tavaré, *Another view of sequential sampling in the birth process with immigration*,
arXiv:2210.07307v2, §2. -/
@[expose] public noncomputable def prefixWeight (g : ℝ → ℝ) :
    (n : ℕ) → ℝ → ℝ → (Fin (n + 1) → ℝ) → ℝ≥0∞
  | 0, a, b, v => if a ≤ b ∧ b < a + v 0 then 1 else 0
  | n + 1, a, b, v => ENNReal.ofReal (g (a + v 0)) * prefixWeight g n (a + v 0) b (Fin.tail v)

private lemma measurable_prefixWeight {g : ℝ → ℝ} (hg : Measurable g) (n : ℕ) (b : ℝ) :
    Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ prefixWeight g n p.1 b p.2) := by
  induction n with
  | zero =>
    unfold prefixWeight
    exact Measurable.ite (by measurability) measurable_const measurable_const
  | succ n ih =>
    have h0 : Measurable (fun p : ℝ × (Fin (n + 1 + 1) → ℝ) ↦ p.1 + p.2 0) :=
      measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd)
    exact (ENNReal.measurable_ofReal.comp (hg.comp h0)).mul
      (ih.comp (h0.prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.succ).comp measurable_snd)))

private lemma lintegral_exp_first {r : ℝ} (hr : 0 < r) {a b : ℝ} {G : ℝ → ℝ}
    (hGm : Measurable G) (hGi : IntervalIntegrable (fun x ↦ r * exp (-(r * (x - a))) * G x)
      volume a b) (hG : ∀ x ∈ Set.Icc a b, 0 ≤ G x) (hab : a ≤ b) :
    (∫⁻ c, ENNReal.ofReal (if a + c ≤ b then G (a + c) else 0) ∂expMeasure r) =
      ENNReal.ofReal (∫ x in a..b, r * exp (-(r * (x - a))) * G x) := by
  let f (x : ℝ) := r * exp (-(r * (x - a))) * G x
  have hci : IntervalIntegrable (fun c ↦ f (a + c)) volume 0 (b - a) := by
    simpa [f] using hGi.comp_add_left a (by exact ENNReal.coe_ne_top)
  have hcomp : (∫ c in (0 : ℝ)..(b - a), f (a + c)) = ∫ x in a..b, f x := by
    simp
  have hm : Measurable (fun c : ℝ ↦ ENNReal.ofReal (if a + c ≤ b then G (a+c) else 0)) := by
    apply ENNReal.measurable_ofReal.comp
    exact Measurable.ite (by measurability) (hGm.comp (by fun_prop)) measurable_const
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (by unfold gammaPDF; fun_prop) hm]
  have he (c : ℝ) : gammaPDF 1 r c * ENNReal.ofReal (if a + c ≤ b then G (a + c) else 0) =
      (Set.Icc 0 (b - a)).indicator (fun c ↦ ENNReal.ofReal (f (a + c))) c := by
    by_cases h0 : 0 ≤ c
    · by_cases h1 : a + c ≤ b
      · rw [indicator_of_mem (show c ∈ Set.Icc 0 (b - a) from ⟨h0, by linarith⟩)]
        change exponentialPDF r c * _ = _
        rw [exponentialPDF_of_nonneg h0, ite_eq_left h1, ← ENNReal.ofReal_mul (by positivity)]
        simp [f]
      · simp [h1, indicator_of_notMem (show c ∉ Set.Icc 0 (b - a) by simp; grind)]
    · rw [gammaPDF_of_neg (lt_of_not_ge h0), zero_mul,
        indicator_of_notMem (fun hh : c ∈ Set.Icc 0 (b - a) ↦ h0 hh.1)]
  simp only [Pi.mul_apply]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Icc_of_le
      (by linarith : 0 ≤ b - a)).mp hci),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ b-a), hcomp]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
  exact mul_nonneg (mul_nonneg hr.le (exp_pos _).le) (hG _ ⟨by linarith [hc.1], by linarith [hc.2]⟩)

private lemma prefix_step {g : ℝ → ℝ} (hg : Measurable g) {n : ℕ} (a b : ℝ)
    (μ : Fin (n + 1 + 1) → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    (∫⁻ v, prefixWeight g (n + 1) a b v ∂Measure.pi μ) =
      ∫⁻ c, ENNReal.ofReal (g (a + c)) *
        ∫⁻ y, prefixWeight g n (a + c) b y ∂Measure.pi (fun i ↦ μ i.succ) ∂μ 0 := by
  let F (z : ℝ × (Fin (n+1) → ℝ)) :=
    ENNReal.ofReal (g (a + z.1)) * prefixWeight g n (a + z.1) b z.2
  have hm : Measurable F := by
    have hc : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) ↦ a + z.1) := by fun_prop
    exact (ENNReal.measurable_ofReal.comp (hg.comp hc)).mul
      ((measurable_prefixWeight hg n b).comp (hc.prodMk measurable_snd))
  have hfold : prefixWeight g (n+1) a b = F ∘ MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0 := by
    funext x
    simp [F, prefixWeight, MeasurableEquiv.piFinSuccAbove, Fin.zero_succAbove]
  rw [hfold, Function.comp_def, (measurePreserving_piFinSuccAbove μ 0).lintegral_comp hm,
    lintegral_prod _ hm.aemeasurable]
  simp only [F, Fin.zero_succAbove]
  congr 1
  funext c
  apply lintegral_const_mul
  exact (measurable_prefixWeight hg n b).comp (measurable_const.prodMk measurable_id)

private lemma exp_survival {r : ℝ} (hr : 0 < r) {d : ℝ} (hd : 0 ≤ d) :
    expMeasure r (Ioi d) = ENNReal.ofReal (exp (-(r * d))) := by
  have := isProbabilityMeasure_expMeasure hr
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (exp_pos _).le]
  change (expMeasure r).real (Ioi d) = _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left hd]
  ring

private lemma prefix_zero (g : ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) :
    (∫⁻ v, prefixWeight g 0 a b v ∂Measure.pi (fun _ : Fin 1 ↦ expMeasure r)) =
      ENNReal.ofReal (if a ≤ b then exp (r*a-r*b) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  by_cases hab : a ≤ b
  · let f : ℝ → ℝ≥0∞ := (Ioi (b-a)).indicator 1
    have hm : Measurable f := measurable_const.indicator measurableSet_Ioi
    have he : prefixWeight g 0 a b = fun v ↦ f (Function.eval 0 v) := by
      funext v
      simp [f, prefixWeight, Set.indicator, hab, sub_lt_iff_lt_add, add_comm]
    rw [he, (measurePreserving_eval (fun _ : Fin 1 ↦ expMeasure r) 0).lintegral_comp hm,
      lintegral_indicator_one measurableSet_Ioi, exp_survival hr (sub_nonneg.mpr hab),
      ite_eq_left hab]
    congr 2
    ring
  · simp [prefixWeight, hab]

/-- The expectation of `prefixWeight g n a b` for independent exponential holding times of rates
`r, r + δ, …, r + n δ`, with `r > 0`, `δ ≥ 0`, and measurable, nonnegative, locally integrable
birth weight `g`. For `a ≤ b` it is the product of the first `n` rates divided by `n!`, times
`exp (r a - (r + n δ)b)` and the `n`-th power of the integral of `exp (δ x) g(x)` over `(a,b)`.
For `a > b` the expected weight is zero. Unit Yule rates are `r = δ = 1`; constant immigration
rates are obtained with `δ = 0`.

Sources: derived here from the holding-time construction of da Silva, Jamshidpey and Tavaré,
*Another view of sequential sampling in the birth process with immigration*, arXiv:2210.07307v2,
§2. -/
public theorem lintegral_prefixWeight {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : ∀ a b, IntervalIntegrable g volume a b) (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ)
    (r a b : ℝ) (hr : 0 < r) :
    (∫⁻ v, prefixWeight g n a b v ∂Measure.pi (fun i : Fin (n+1) ↦
      expMeasure (r + (i : ℝ) * δ))) = ENNReal.ofReal (if a ≤ b then
        (∏ j ∈ Finset.range n, (r+(j:ℝ)*δ)) / n.factorial * exp (r*a - (r+(n:ℝ)*δ)*b) *
          (∫ x in a..b, exp (δ*x) * g x) ^ n else 0) := by
  induction n generalizing r a with
  | zero => simpa using prefix_zero g a b r hr
  | succ n ih =>
    let μ (i : Fin (n+1+1)) := expMeasure (r + (i:ℝ)*δ)
    have hprob (i : Fin (n+1+1)) : IsProbabilityMeasure (μ i) :=
      isProbabilityMeasure_expMeasure (by positivity)
    have htail : (fun i : Fin (n+1) ↦ μ i.succ) =
        fun i : Fin (n+1) ↦ expMeasure (r+δ+(i:ℝ)*δ) := by
      funext i; dsimp [μ]; congr 1; push_cast; ring
    rw [prefix_step hg a b μ, htail]
    simp_rw [ih (r+δ) _ (by positivity)]
    have hμ0 : μ 0 = expMeasure r := by simp [μ]
    rw [hμ0]
    let f (x : ℝ) := exp (δ*x) * g x
    have hfi (l u : ℝ) : IntervalIntegrable f volume l u :=
      (hgi l u).continuousOn_mul (by fun_prop)
    let H (x : ℝ) := ∫ u in x..b, f u
    have hH : Continuous H := by
      have hc := intervalIntegral.continuous_primitive hfi b
      simp only [H, intervalIntegral.integral_symm b]
      fun_prop
    let C := (∏ j ∈ Finset.range n, (r+δ+(j:ℝ)*δ)) / n.factorial
    let L := r + ((n:ℝ)+1)*δ
    let G (x : ℝ) := g x * (C * exp ((r+δ)*x-L*b) * H x ^ n)
    have hG (x : ℝ) (hx : x ≤ b) : 0 ≤ G x := by
      have hx0 : 0 ≤ H x := intervalIntegral.integral_nonneg hx (fun u _ ↦ mul_nonneg
        (exp_pos _).le (hg0 u))
      have hC : 0 ≤ C := by dsimp [C]; positivity
      dsimp [G]; have := hg0 x; positivity
    have hfun (c : ℝ) : ENNReal.ofReal (g (a+c)) * ENNReal.ofReal
        (if a+c ≤ b then C * exp ((r+δ)*(a+c)-(r+δ+(n:ℝ)*δ)*b) * H (a+c)^n else 0) =
        ENNReal.ofReal (if a+c ≤ b then G (a+c) else 0) := by
      by_cases h : a+c ≤ b
      · simp only [h, ↓reduceIte, G, ← ENNReal.ofReal_mul (hg0 _)]
        rw [show r+δ+(n:ℝ)*δ = L by dsimp [L]; ring]
      · simp [h]
    calc
      _ = ∫⁻ c, ENNReal.ofReal (if a+c ≤ b then G (a+c) else 0) ∂expMeasure r :=
        lintegral_congr hfun
      _ = _ := ?_
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab]
      let D := r*C*exp (r*a-L*b)
      have hid (x : ℝ) : r * exp (-(r*(x-a))) * G x = D * (f x * H x ^ n) := by
        dsimp only [G, D, f]
        have he : exp (-(r*(x-a))) * exp ((r+δ)*x-L*b) = exp (r*a-L*b) * exp (δ*x) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
        linear_combination r * g x * C * H x ^ n * he
      have hGm : Measurable G := by dsimp [G]; fun_prop
      have hInt : IntervalIntegrable (fun x ↦ r * exp (-(r*(x-a))) * G x) volume a b := by
        simp_rw [hid]
        exact ((hfi a b).mul_continuousOn ((hH.pow n).continuousOn)).const_mul D
      rw [lintegral_exp_first hr hGm hInt (fun x hx ↦ hG x hx.2) hab]
      simp_rw [hid]
      rw [intervalIntegral.integral_const_mul, show (∫ x in a..b, f x * H x ^ n) = _ from
        integral_weight_tail_pow (hfi a b) n]
      congr 1
      have hc : (∏ j ∈ Finset.range (n+1), (r+(j:ℝ)*δ)) =
          r * ∏ j ∈ Finset.range n, (r+δ+(j:ℝ)*δ) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add_one]
        rw [mul_comm]; congr 1; apply Finset.prod_congr rfl; intros; ring
      rw [hc, Nat.factorial_succ]
      dsimp only [D, C, L, f]
      push_cast
      field_simp
    · rw [ite_eq_right hab, ENNReal.ofReal_zero]
      apply (lintegral_eq_zero_iff' (by
        refine ENNReal.measurable_ofReal.comp_aemeasurable (Measurable.aemeasurable ?_)
        apply Measurable.ite (by measurability) _ measurable_const
        have hGm : Measurable G := by dsimp [G]; fun_prop
        exact hGm.comp (by fun_prop))).2
      have hpos : ∀ᵐ c ∂expMeasure r, 0 ≤ c := by
        rw [ae_iff]; change expMeasure r {c | ¬ 0 ≤ c} = 0
        simp only [not_le]; change expMeasure r (Iio 0) = 0
        rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
        exact lintegral_gammaPDF_of_nonpos le_rfl
      filter_upwards [hpos] with c hc
      simp [show ¬ a+c ≤ b by linarith]

private lemma prefixWeight_seq (g : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : ℕ → ℝ) :
    prefixWeight g n a b (fun i ↦ w i) =
      if a + (∑ j ∈ Finset.range n, w j) ≤ b ∧ b < a + ∑ j ∈ Finset.range (n+1), w j then
        ∏ l ∈ Finset.range n, ENNReal.ofReal (g (a + ∑ j ∈ Finset.range (l+1), w j))
      else 0 := by
  induction n generalizing a w with
  | zero => simp [prefixWeight]
  | succ n ih =>
    have hsum (l : ℕ) : a + (∑ j ∈ Finset.range (l+1), w j) =
        a + w 0 + ∑ j ∈ Finset.range l, w (j+1) := by rw [Finset.sum_range_succ']; ring
    change ENNReal.ofReal (g (a+w 0)) * prefixWeight g n (a+w 0) b
      (fun i ↦ w ((i:ℕ)+1)) = _
    rw [ih (a+w 0) (fun j ↦ w (j+1)), hsum n, hsum (n+1)]
    split_ifs with h
    · rw [Finset.prod_range_succ']
      simp only [zero_add, Finset.sum_range_one, mul_comm (ENNReal.ofReal (g (a+w 0)))]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [hsum (j+1)]
    · simp

/-- The weighted probability of the gap after the first `n` arrivals of independent exponential
clocks with rates `r + i δ`. The times are `a + S_j`, where `S_j` is the sum of the first `j`
holding times. The integral is for `S_n ≤ b-a < S_{n+1}` and weights the first `n` arrivals by
a measurable nonnegative locally integrable function `g`. This includes the constant-rate
immigration clocks (`δ = 0`) and the clocks of a unit Yule family (`r = δ = 1`).

Sources: derived here from the independent holding times of da Silva, Jamshidpey and Tavaré,
*Another view of sequential sampling in the birth process with immigration*, arXiv:2210.07307v2,
§2. -/
public theorem lintegral_weighted_birth_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hW : ∀ i, HasLaw (W i) (expMeasure (r + (i : ℝ) * δ)) P) (hi : iIndepFun W P)
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : ∀ a b, IntervalIntegrable g volume a b) (n : ℕ) (a b : ℝ) (hab : a ≤ b) :
    (∫⁻ ω, if a + PoissonProcess.arrivalTime W n ω ≤ b ∧
        b < a + PoissonProcess.arrivalTime W (n+1) ω then
      ∏ i ∈ Finset.range n, ENNReal.ofReal (g (a + PoissonProcess.arrivalTime W (i+1) ω))
      else 0 ∂P) = ENNReal.ofReal ((∏ j ∈ Finset.range n, (r+(j:ℝ)*δ)) / n.factorial *
        exp (r*a - (r+(n:ℝ)*δ)*b) * (∫ x in a..b, exp (δ*x) * g x) ^ n) := by
  have hprob (i : Fin (n+1)) : IsProbabilityMeasure (expMeasure (r+(i:ℝ)*δ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hlaw := (hi.precomp (Fin.val_injective (n := n+1))).hasLaw_pi
    (fun i : Fin (n+1) ↦ hW (i:ℕ))
  have hm : Measurable (prefixWeight g n a b) :=
    (measurable_prefixWeight hg n b).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ ω, prefixWeight g n a b (fun i ↦ W i ω) ∂P :=
      lintegral_congr fun ω ↦ (prefixWeight_seq g n a b (fun i ↦ W i ω)).symm
    _ = _ := by
      rw [hlaw.lintegral_comp hm.aemeasurable, lintegral_prefixWeight hg hg0 hgi δ hδ n r a b hr,
        ite_eq_left hab]

end Domains.Biology.PopulationGenetics.YuleImmigration
