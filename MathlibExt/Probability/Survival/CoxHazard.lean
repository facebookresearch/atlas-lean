/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Survival functions with a hazard rate, and the first point of a Cox process

* `exp_neg_integral_eq_one_sub_integral` and `eq_exp_integral_of_eq_one_add_integral`: for a rate
  `a` integrable on `[0, t]`, `S(s) = exp(-∫_0^s a)` is the unique solution of
  `S(s) = 1 - ∫_0^s a S` on `[0, t]` (absolutely continuous calculus, so `a` need only be
  integrable).
* `survival_eq_exp_neg_integral_hazard`: a survival function with `S(s) = 1 - ∫_0^s H` and
  `0 ≤ H ≤ c S` is `S(t) = exp(-∫_0^t H / S)`, the exponential of minus the integrated
  conditional hazard.
* `coxFirstPoint ρ e`: the first point of the Poisson process with intensity `ρ`, obtained from
  the first point `e` of a unit-rate Poisson process by the time change `m(t) = ∫_0^t ρ`
  (`integratedIntensity`). `IsCoxConstruction μ Y E r c`: a standard exponential clock `E`
  independent of path information `Y` that determines a bounded intensity `r(Y, ·)`; its first
  point is `coxTime Y E r`.
* For `T = coxTime Y E r` and `t ≥ 0`: `IsCoxConstruction.measureReal_survival_inter`,
  `Pr(T > t, Y ∈ B) = E[exp(-m_Y(t)); Y ∈ B]` (given the path, `T` exceeds `t` with probability
  `exp(-m_Y(t))`); `IsCoxConstruction.measureReal_le`, `Pr(T ≤ t) = 1 - E[exp(-m_Y(t))]`;
  `IsCoxConstruction.measureReal_survival_eq_exp_neg_integral_hazard`,
  `Pr(T > t) = exp(-∫_0^t E[r(Y, u) | T > u] du)`.
* `survivalMGF μ Z A s = E[e^{-s Z} 𝟙_A]`, with `M(0) = Pr(A)` and
  `∂_s^k M(0) / M(0) = E[(-Z)^k | A]` when `Z` has an exponential moment on `A`.

Conventions: `T` takes values in `[0, ∞]`, and is `∞` when the integrated intensity never
reaches the clock. A conditional expectation given an event `A` is written as a ratio with
`Pr(A)`, read as `0` when `Pr(A) = 0`.

References: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157 (doubly stochastic Poisson
processes); J. Wirtz and S. Guindon, Theoretical Population Biology 146 (2022), 15–28
(arXiv:2109.05833v1), Sections 3–4 (hazard representation and survival-restricted transform).
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Survival functions with a hazard rate -/

private lemma absolutelyContinuousOnInterval_exp_comp {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun s => exp (g s)) a b := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (s := Icc (-C) C) (n := 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine hK.comp_absolutelyContinuousOnInterval (g := g) (fun s hs => ?_) hg
  have := hC s hs
  rw [Real.norm_eq_abs, abs_le] at this
  exact ⟨this.1, this.2⟩

/-- **The exponential of minus an integrated rate solves the survival equation.** For a rate `a`
integrable on `[0, t]`, the function `S(s) = exp(-∫_0^s a)` satisfies
`S(t) = 1 - ∫_0^t a(u) S(u) du`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.1, Eqs. (17)–(18). -/
theorem exp_neg_integral_eq_one_sub_integral {a : ℝ → ℝ} {t : ℝ}
    (ha : IntervalIntegrable a volume 0 t) :
    exp (-∫ u in 0..t, a u) = 1 - ∫ u in 0..t, a u * exp (-∫ v in 0..u, a v) := by
  have hA : AbsolutelyContinuousOnInterval (fun s => ∫ u in 0..s, a u) 0 t :=
    ha.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hE : AbsolutelyContinuousOnInterval (fun s => exp (-∫ u in 0..s, a u)) 0 t :=
    absolutelyContinuousOnInterval_exp_comp (g := fun s => -∫ u in 0..s, a u) hA.neg
  have h := hE.integral_deriv_eq_sub
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero] at h
  have hd : ∫ x in 0..t, deriv (fun s => exp (-(∫ u in 0..s, a u))) x =
      ∫ x in 0..t, -(a x * exp (-∫ v in 0..x, a v)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ha.ae_hasDerivAt_integral] with x hx hxt
    have hx' := hx (uIoc_subset_uIcc hxt) 0 left_mem_uIcc
    have h3 : HasDerivAt (fun s => exp (-∫ u in 0..s, a u))
        (exp (-∫ u in 0..x, a u) * -(a x)) x := hx'.neg.exp
    rw [h3.deriv]
    ring
  rw [hd, intervalIntegral.integral_neg] at h
  linarith

/-- **Uniqueness for the linear survival equation.** If `a` is integrable on `[0, t]`, `t ≥ 0`,
`a y` is integrable on `[0, t]`, and `y(s) = 1 + ∫_0^s a(u) y(u) du` for every `s ∈ [0, t]`,
then `y(t) = exp(∫_0^t a)`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.1, Eqs. (17)–(18). -/
theorem eq_exp_integral_of_eq_one_add_integral {a y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : IntervalIntegrable a volume 0 t)
    (hay : IntervalIntegrable (fun u => a u * y u) volume 0 t)
    (hy : ∀ s ∈ Icc 0 t, y s = 1 + ∫ u in 0..s, a u * y u) :
    y t = exp (∫ u in 0..t, a u) := by
  have hA : AbsolutelyContinuousOnInterval (fun s => ∫ u in 0..s, a u) 0 t :=
    ha.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hI : AbsolutelyContinuousOnInterval (fun s => ∫ u in 0..s, a u * y u) 0 t :=
    hay.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 t :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hY : AbsolutelyContinuousOnInterval (fun s => 1 + ∫ u in 0..s, a u * y u) 0 t :=
    h1.add hI
  have hE : AbsolutelyContinuousOnInterval (fun s => exp (-∫ u in 0..s, a u)) 0 t :=
    absolutelyContinuousOnInterval_exp_comp (g := fun s => -∫ u in 0..s, a u) hA.neg
  have hG : AbsolutelyContinuousOnInterval
      (fun s => (1 + ∫ u in 0..s, a u * y u) * exp (-∫ u in 0..s, a u)) 0 t :=
    hY.fun_mul hE
  have hG0 : ∀ᵐ x, x ∈ uIcc 0 t →
      HasDerivAt (fun s => (1 + ∫ u in 0..s, a u * y u) * exp (-∫ u in 0..s, a u)) 0 x := by
    filter_upwards [ha.ae_hasDerivAt_integral, hay.ae_hasDerivAt_integral] with x hx hxy hxt
    have h1 := (hxy hxt 0 left_mem_uIcc).const_add 1
    have h2 : HasDerivAt (fun s => exp (-∫ u in 0..s, a u))
        (exp (-∫ u in 0..x, a u) * -(a x)) x := (hx hxt 0 left_mem_uIcc).neg.exp
    convert h1.fun_mul h2 using 1
    rw [uIcc_of_le ht] at hxt
    rw [← hy x hxt]
    ring
  obtain ⟨C, hC⟩ := hG.const_of_ae_hasDerivAt_zero hG0
  have hCt := hC t right_mem_uIcc
  have hC0 := hC 0 left_mem_uIcc
  simp only [intervalIntegral.integral_same, add_zero, neg_zero, exp_zero, mul_one] at hC0
  rw [← hy t ⟨ht, le_rfl⟩, ← hC0] at hCt
  have := congrArg (· * exp (∫ u in 0..t, a u)) hCt
  simp only [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, one_mul] at this
  exact this

/-- **Survival probability from the conditional hazard.** Let `S(s) = Pr(T > s)` and
`H(s) = E[r_s 𝟙{T > s}]` for an instantaneous rate `0 ≤ r_s ≤ c`, so that
`0 ≤ H(s) ≤ c S(s)`, and suppose `S(s) = 1 - ∫_0^s H` for `s ∈ [0, t]` (the integrated form of
`Pr(T ≤ s + h | T > s) = h E[r_s | T > s] + o(h)`), with `H` integrable on `[0, t]`. Then
`S(t) = exp(-∫_0^t H(u) / S(u) du)`, the exponential of minus the integrated conditional hazard
`E[r_u | T > u] = H(u) / S(u)` (`S` is automatically positive, and the quotient is read as `0`
where `S` vanishes).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.1, Eqs. (17)–(21). -/
theorem survival_eq_exp_neg_integral_hazard {S H : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hH : IntervalIntegrable H volume 0 t)
    (hHS : ∀ u ∈ Icc 0 t, 0 ≤ H u ∧ H u ≤ c * S u)
    (hS : ∀ s ∈ Icc 0 t, S s = 1 - ∫ u in 0..s, H u) :
    S t = exp (-∫ u in 0..t, H u / S u) := by
  have hSH : ∀ u ∈ Icc 0 t, -(H u / S u) * S u = -H u := by
    intro u hu
    by_cases h0 : S u = 0
    · have := hHS u hu
      rw [h0, mul_zero] at this
      rw [h0, show H u = 0 by linarith [this.1, this.2]]; simp
    · field_simp
  have hcont : ContinuousOn S (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
      (f := H) (by
        rw [uIcc_of_le ht]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 hH)
    rw [uIcc_of_le ht] at this
    exact (continuousOn_const.sub this).congr fun s hs => hS s hs
  have hbound : ∀ u ∈ Icc 0 t, ‖H u / S u‖ ≤ c := by
    intro u hu
    obtain ⟨h1, h2⟩ := hHS u hu
    rcases lt_or_ge 0 (S u) with hpos | hnpos
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h1 hpos.le), div_le_iff₀ hpos]
      linarith
    · have : H u = 0 := by nlinarith
      simp [this, hc]
  have hratio : IntervalIntegrable (fun u => H u / S u) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ c ?_
    · have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hH).aestronglyMeasurable
      have h2 : AEStronglyMeasurable S (volume.restrict (Ioc 0 t)) :=
        (hcont.aestronglyMeasurable (μ := volume) measurableSet_Icc).mono_set Ioc_subset_Icc_self
      exact (h1.aemeasurable.div h2.aemeasurable).aestronglyMeasurable
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu =>
        hbound u (Ioc_subset_Icc_self hu))
  have heq := eq_exp_integral_of_eq_one_add_integral (a := fun u => -(H u / S u)) (y := S) ht
    hratio.neg ?_ ?_
  · rw [heq, intervalIntegral.integral_neg]
  · refine hH.neg.congr ?_
    intro u hu
    rw [uIoc_of_le ht] at hu
    exact (hSH u (Ioc_subset_Icc_self hu)).symm
  · intro s hs
    have hcongr : ∫ u in 0..s, -(H u / S u) * S u = ∫ u in 0..s, -H u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hs.1] at hu
      exact hSH u ⟨hu.1, hu.2.trans hs.2⟩
    rw [hS s hs, hcongr, intervalIntegral.integral_neg]
    ring

/-! ### The first point of a Cox process -/

/-- **Integrated intensity of a rate path.** `m(t) = ∫_0^t ρ(u) du` for a rate path `ρ`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eq. (23). -/
noncomputable def integratedIntensity (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, ρ u

/-- **First point of a Cox process.** Given a rate path `ρ ≥ 0` and the first point `e` of a
unit-rate Poisson process on `[0, ∞)`, the first point of the Poisson process with intensity `ρ`
obtained from it by the time change `m(t) = ∫_0^t ρ` is `inf {s ≥ 0 : e ≤ m(s)}`, which is `∞`
when `m` never reaches `e`.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x. -/
noncomputable def coxFirstPoint (ρ : ℝ → ℝ) (e : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : e ≤ integratedIntensity ρ s), (s : ℝ≥0∞)

private lemma intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ u, |g u| ≤ C) (a b : ℝ) : IntervalIntegrable g volume a b :=
  ⟨IntegrableOn.of_bound measure_Ioc_lt_top hg.aestronglyMeasurable C
      (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u),
    IntegrableOn.of_bound measure_Ioc_lt_top hg.aestronglyMeasurable C
      (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u)⟩

private lemma integratedIntensity_mono {ρ : ℝ → ℝ} (hρ0 : ∀ u, 0 ≤ ρ u)
    (hρi : ∀ a b, IntervalIntegrable ρ volume a b) {s t : ℝ} (hst : s ≤ t) :
    integratedIntensity ρ s ≤ integratedIntensity ρ t := by
  unfold integratedIntensity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hρi 0 s) (hρi s t)]
  have := intervalIntegral.integral_nonneg (μ := volume) hst (fun u _ => hρ0 u)
  linarith

/-- **Survival event of the first point of a Cox process.** For a nonnegative locally integrable
rate `ρ` and `t ≥ 0`, the first point exceeds `t` exactly when the integrated intensity at `t`
is below the unit-rate clock `e`: `t < T ↔ m(t) < e`.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x. -/
theorem ofReal_lt_coxFirstPoint_iff {ρ : ℝ → ℝ} (hρ0 : ∀ u, 0 ≤ ρ u)
    (hρi : ∀ a b, IntervalIntegrable ρ volume a b) {e t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < coxFirstPoint ρ e ↔ integratedIntensity ρ t < e := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : coxFirstPoint ρ e ≤ ENNReal.ofReal t := by
      refine iInf₂_le_of_le t.toNNReal ?_ le_rfl
      rwa [Real.coe_toNNReal t ht]
    exact absurd h (not_lt.2 this)
  · intro h
    have hcont : Continuous (integratedIntensity ρ) :=
      intervalIntegral.continuous_primitive hρi 0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcont.tendsto t).eventually (gt_mem_nhds h))
    have hle : ENNReal.ofReal (t + δ / 2) ≤ coxFirstPoint ρ e := by
      refine le_iInf₂ fun s hs => ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push Not at hlt
      rcases le_or_gt t s with hts | hst
      · have : dist (s : ℝ) t < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        exact absurd hs (not_le.2 (hball this))
      · exact absurd hs (not_le.2 ((integratedIntensity_mono hρ0 hρi hst.le).trans_lt h))
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le hle

private lemma measurable_integratedIntensity {𝒴 : Type*} [MeasurableSpace 𝒴]
    {r : 𝒴 → ℝ → ℝ} (hr : Measurable (Function.uncurry r)) (t : ℝ) :
    Measurable fun y => integratedIntensity (r y) t := by
  have h1 := (hr.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioc 0 t))).measurable
  have h2 := (hr.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioc t 0))).measurable
  change Measurable fun y => (∫ u in Ioc 0 t, r y u) - ∫ u in Ioc t 0, r y u
  exact h1.sub h2

section Cox

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

/-- **Cox-process construction of a random time.** The path information `Y` (with values in
any measurable space `𝒴`, for example the path of a driving process) determines the
intensity `u ↦ r(Y, u)`, jointly measurable with `0 ≤ r ≤ c`; the clock `E` is a
standard exponential variable (`Pr(E > a) = e^{-a}` for `a ≥ 0`, the first point of a unit-rate
Poisson process), independent of `Y`.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x. -/
structure IsCoxConstruction (μ : Measure Ω) (Y : Ω → 𝒴) (E : Ω → ℝ) (r : 𝒴 → ℝ → ℝ) (c : ℝ) :
    Prop where
  /-- The path information is a random variable. -/
  measurable_path : Measurable Y
  /-- The clock is a random variable. -/
  measurable_clock : Measurable E
  /-- The clock is independent of the path information. -/
  indep : IndepFun Y E μ
  /-- The clock is standard exponential. -/
  clock_tail : ∀ a, 0 ≤ a → μ {ω | a < E ω} = ENNReal.ofReal (exp (-a))
  /-- The intensity is jointly measurable in the path and the time. -/
  measurable_rate : Measurable (Function.uncurry r)
  /-- The intensity is nonnegative. -/
  rate_nonneg : ∀ y u, 0 ≤ r y u
  /-- The intensity is bounded by `c`. -/
  rate_le : ∀ y u, r y u ≤ c

/-- **First point of a Cox construction.** The first point of the Poisson process with
intensity `u ↦ r(Y, u)`, driven by the exponential clock `E`.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x. -/
noncomputable def coxTime (Y : Ω → 𝒴) (E : Ω → ℝ) (r : 𝒴 → ℝ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  coxFirstPoint (r (Y ω)) (E ω)

namespace IsCoxConstruction

variable {μ : Measure Ω} {Y : Ω → 𝒴} {E : Ω → ℝ} {r : 𝒴 → ℝ → ℝ} {c : ℝ}

private lemma intervalIntegrable_rate (h : IsCoxConstruction μ Y E r c) (y : 𝒴) (a b : ℝ) :
    IntervalIntegrable (r y) volume a b :=
  intervalIntegrable_of_measurable_bounded h.measurable_rate.of_uncurry_left
    (fun u => by rw [abs_of_nonneg (h.rate_nonneg y u)]; exact h.rate_le y u) a b

private lemma integratedIntensity_nonneg (h : IsCoxConstruction μ Y E r c) (y : 𝒴) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ integratedIntensity (r y) t :=
  intervalIntegral.integral_nonneg ht fun u _ => h.rate_nonneg y u

private lemma survival_iff (h : IsCoxConstruction μ Y E r c) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    ENNReal.ofReal t < coxTime Y E r ω ↔ integratedIntensity (r (Y ω)) t < E ω :=
  ofReal_lt_coxFirstPoint_iff (h.rate_nonneg _) (h.intervalIntegrable_rate _) ht

/-- **The survival event is measurable.** For `t ≥ 0`, `{T > t}` is an event.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x. -/
theorem measurableSet_survival (h : IsCoxConstruction μ Y E r c) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {ω | ENNReal.ofReal t < coxTime Y E r ω} := by
  have : {ω | ENNReal.ofReal t < coxTime Y E r ω} =
      {ω | integratedIntensity (r (Y ω)) t < E ω} := by
    ext ω; exact h.survival_iff ht ω
  rw [this]
  exact measurableSet_lt ((measurable_integratedIntensity h.measurable_rate t).comp
    h.measurable_path) h.measurable_clock

/-- **Cox survival, weighted by a function of the path.** For a Cox construction with first time
`T`, any bounded measurable `f` on the path space and `t ≥ 0` satisfy
`E[f(Y) 𝟙{T > t}] = E[f(Y) exp(-m_Y(t))]`, where `m_Y(t) = ∫_0^t r(Y, u) du`.
The clock tail at zero has measure one, so independence of the clock from the path implies
that the whole space has measure one.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x;
J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eq. (23). -/
theorem integral_mul_indicator_survival
    (h : IsCoxConstruction μ Y E r c) {f : 𝒴 → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ y, |f y| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (Y ω) * {ω | ENNReal.ofReal t < coxTime Y E r ω}.indicator 1 ω ∂μ =
      ∫ ω, f (Y ω) * exp (-integratedIntensity (r (Y ω)) t) ∂μ := by
  haveI : IsProbabilityMeasure μ := ⟨by
    have htail : μ (E ⁻¹' Ioi (0 : ℝ)) = 1 := by
      change μ {ω | 0 < E ω} = 1
      simpa only [neg_zero, exp_zero, ENNReal.ofReal_one] using h.clock_tail 0 le_rfl
    have hind := h.indep.measure_inter_preimage_eq_mul
      univ (Ioi (0 : ℝ)) MeasurableSet.univ measurableSet_Ioi
    rw [preimage_univ, univ_inter, htail, mul_one] at hind
    exact hind.symm⟩
  have hm := measurable_integratedIntensity h.measurable_rate t
  let g : 𝒴 × ℝ → ℝ := fun p => f p.1 * if integratedIntensity (r p.1) t < p.2 then 1 else 0
  have hg : Measurable g := (hf.comp measurable_fst).mul (Measurable.ite
    (measurableSet_lt (hm.comp measurable_fst) measurable_snd) measurable_const measurable_const)
  have hlhs : ∀ ω, f (Y ω) * {ω | ENNReal.ofReal t < coxTime Y E r ω}.indicator 1 ω =
      g (Y ω, E ω) := by
    intro ω
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h.survival_iff ht ω]
  simp_rw [hlhs]
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map h.measurable_path.aemeasurable
    h.measurable_clock.aemeasurable).1 h.indep
  rw [← integral_map (μ := μ) (h.measurable_path.prodMk h.measurable_clock).aemeasurable
    hg.aestronglyMeasurable, hmap]
  have hgi : Integrable g ((μ.map Y).prod (μ.map E)) := by
    refine Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun p => ?_)
    have h1 := hfC p.1
    have h0 : 0 ≤ C := (abs_nonneg _).trans h1
    simp only [g]
    split_ifs <;> simp [Real.norm_eq_abs, h1, h0]
  rw [integral_prod g hgi]
  have hinner : ∀ y, ∫ e, g (y, e) ∂(μ.map E) = f y * exp (-integratedIntensity (r y) t) := by
    intro y
    have hpos := h.integratedIntensity_nonneg y ht
    have hfun : (fun e => g (y, e)) =
        fun e => f y * (Ioi (integratedIntensity (r y) t)).indicator (fun _ => (1 : ℝ)) e := by
      ext e; simp [g, Set.indicator_apply]
    rw [hfun, integral_const_mul, integral_indicator_const _ measurableSet_Ioi, Measure.real,
      Measure.map_apply h.measurable_clock measurableSet_Ioi, smul_eq_mul, mul_one]
    have hpre : E ⁻¹' Ioi (integratedIntensity (r y) t) =
        {ω | integratedIntensity (r y) t < E ω} := rfl
    rw [hpre, h.clock_tail _ hpos, ENNReal.toReal_ofReal (exp_pos _).le]
  simp_rw [hinner]
  exact integral_map h.measurable_path.aemeasurable
    (hf.mul (Real.measurable_exp.comp hm.neg)).aestronglyMeasurable

/-- **Conditional survival given the path (Cox description).** For every measurable set `B` of
paths and `t ≥ 0`, `Pr(T > t, Y ∈ B) = E[exp(-m_Y(t)); Y ∈ B]`: given the path,
`Pr(T ≤ t | Y) = 1 - exp(-∫_0^t r(Y, u) du)`.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x;
J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eq. (23). -/
theorem measureReal_survival_inter (h : IsCoxConstruction μ Y E r c)
    {B : Set 𝒴} (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    μ.real ({ω | ENNReal.ofReal t < coxTime Y E r ω} ∩ Y ⁻¹' B) =
      ∫ ω in Y ⁻¹' B, exp (-integratedIntensity (r (Y ω)) t) ∂μ := by
  have hS := h.measurableSet_survival ht
  have hYB : MeasurableSet (Y ⁻¹' B) := h.measurable_path hB
  have key := h.integral_mul_indicator_survival (f := B.indicator (1 : 𝒴 → ℝ))
    ((measurable_one : Measurable (1 : 𝒴 → ℝ)).indicator hB) (C := 1) (fun y => by
      by_cases hy : y ∈ B <;> simp [hy]) ht
  have hl : ∀ ω, B.indicator (1 : 𝒴 → ℝ) (Y ω) *
      {ω | ENNReal.ofReal t < coxTime Y E r ω}.indicator 1 ω =
      ({ω | ENNReal.ofReal t < coxTime Y E r ω} ∩ Y ⁻¹' B).indicator 1 ω := by
    intro ω
    by_cases h1 : Y ω ∈ B <;> by_cases h2 : ENNReal.ofReal t < coxTime Y E r ω <;>
      simp [h1, h2]
  have hr : ∀ ω, B.indicator (1 : 𝒴 → ℝ) (Y ω) * exp (-integratedIntensity (r (Y ω)) t) =
      (Y ⁻¹' B).indicator (fun ω => exp (-integratedIntensity (r (Y ω)) t)) ω := by
    intro ω
    by_cases h1 : Y ω ∈ B <;> simp [h1]
  simp_rw [hl, hr] at key
  rw [integral_indicator_one (hS.inter hYB), integral_indicator hYB] at key
  exact key

/-- **Distribution of the first point of a Cox construction.** For `t ≥ 0`,
`Pr(T ≤ t) = 1 - E[exp(-∫_0^t r(Y, u) du)]`: the conditional distribution given the path,
averaged over all paths.

Source: D. R. Cox, "Some statistical methods connected with series of events", Journal of
the Royal Statistical Society, Series B 17 (1955), 129–157,
doi:10.1111/j.2517-6161.1955.tb00188.x;
J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eq. (24). -/
theorem measureReal_le (h : IsCoxConstruction μ Y E r c) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | coxTime Y E r ω ≤ ENNReal.ofReal t} =
      1 - ∫ ω, exp (-integratedIntensity (r (Y ω)) t) ∂μ := by
  have key := h.measureReal_survival_inter MeasurableSet.univ ht
  simp only [Set.preimage_univ, Set.inter_univ, Measure.restrict_univ] at key
  have hc : {ω | coxTime Y E r ω ≤ ENNReal.ofReal t} =
      {ω | ENNReal.ofReal t < coxTime Y E r ω}ᶜ := by
    ext ω; simp
  rw [hc, measureReal_compl (h.measurableSet_survival ht), key, probReal_univ]

/-- **Hazard representation of the first point of a Cox construction.** For `t ≥ 0`,
`Pr(T > t) = exp(-∫_0^t E[r(Y, u) 𝟙{T > u}] / Pr(T > u) du)`: the survival probability is the
exponential of minus the integrated conditional hazard `E[r(Y, u) | T > u]`. Unlike the Cox
formula `Pr(T > t) = E[exp(-∫_0^t r(Y, u) du)]`, the expectation here is conditioned on survival
and sits inside the exponential.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.1, Eq. (20), and Remark 1. -/
theorem measureReal_survival_eq_exp_neg_integral_hazard [IsProbabilityMeasure μ]
    (h : IsCoxConstruction μ Y E r c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ENNReal.ofReal t < coxTime Y E r ω} =
      exp (-∫ u in 0..t,
        (∫ ω, r (Y ω) u * {ω | ENNReal.ofReal u < coxTime Y E r ω}.indicator 1 ω ∂μ) /
          μ.real {ω | ENNReal.ofReal u < coxTime Y E r ω}) := by
  set S : ℝ → ℝ := fun u => μ.real {ω | ENNReal.ofReal u < coxTime Y E r ω}
  set H : ℝ → ℝ := fun u => ∫ ω, r (Y ω) u * exp (-integratedIntensity (r (Y ω)) u) ∂μ
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  have hrc : ∀ y u, |r y u| ≤ max c 0 := fun y u => by
    rw [abs_of_nonneg (h.rate_nonneg y u)]; exact (h.rate_le y u).trans (le_max_left _ _)
  -- joint measurability of the integrated intensity and of the hazard integrand
  have hK : Measurable fun p : 𝒴 × ℝ => integratedIntensity (r p.1) p.2 := by
    have := measurable_uncurry_of_continuous_of_measurable
      (u := fun (u : ℝ) (y : 𝒴) => integratedIntensity (r y) u)
      (fun y => intervalIntegral.continuous_primitive (h.intervalIntegrable_rate y) 0)
      (fun u => measurable_integratedIntensity h.measurable_rate u)
    exact this.comp measurable_swap
  have hYid : Measurable fun p : Ω × ℝ => (Y p.1, p.2) :=
    (h.measurable_path.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable fun p : Ω × ℝ =>
      r (Y p.1) p.2 * exp (-integratedIntensity (r (Y p.1)) p.2) :=
    (h.measurable_rate.comp hYid).mul (Real.measurable_exp.comp (hK.comp hYid).neg)
  -- survival as an expectation, and the hazard identity
  have hSexp : ∀ u, 0 ≤ u → S u = ∫ ω, exp (-integratedIntensity (r (Y ω)) u) ∂μ := by
    intro u hu
    have key := h.measureReal_survival_inter MeasurableSet.univ hu
    simpa only [Set.preimage_univ, Set.inter_univ, Measure.restrict_univ] using key
  have hHind : ∀ u, 0 ≤ u →
      ∫ ω, r (Y ω) u * {ω | ENNReal.ofReal u < coxTime Y E r ω}.indicator 1 ω ∂μ = H u :=
    fun u hu => h.integral_mul_indicator_survival h.measurable_rate.of_uncurry_right
      (fun y => hrc y u) hu
  have hexp_meas : ∀ u, Measurable fun ω => exp (-integratedIntensity (r (Y ω)) u) := fun u =>
    Real.measurable_exp.comp ((measurable_integratedIntensity h.measurable_rate u).comp
      h.measurable_path).neg
  have hexp_le : ∀ u, 0 ≤ u → ∀ ω, exp (-integratedIntensity (r (Y ω)) u) ≤ 1 := fun u hu ω =>
    exp_le_one_iff.2 (neg_nonpos.2 (h.integratedIntensity_nonneg _ hu))
  have hprod_le : ∀ u, 0 ≤ u → ∀ ω,
      ‖r (Y ω) u * exp (-integratedIntensity (r (Y ω)) u)‖ ≤ max c 0 := by
    intro u hu ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc |r (Y ω) u| * exp (-integratedIntensity (r (Y ω)) u) ≤ max c 0 * 1 :=
          mul_le_mul (hrc _ _) (hexp_le u hu ω) (exp_pos _).le hc0
      _ = max c 0 := mul_one _
  have hexp_int : ∀ u, 0 ≤ u →
      Integrable (fun ω => exp (-integratedIntensity (r (Y ω)) u)) μ := fun u hu =>
    Integrable.of_bound (hexp_meas u).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hexp_le u hu ω)
  have hrexp_int : ∀ u, 0 ≤ u →
      Integrable (fun ω => r (Y ω) u * exp (-integratedIntensity (r (Y ω)) u)) μ := fun u hu =>
    Integrable.of_bound ((h.measurable_rate.of_uncurry_right.comp h.measurable_path).mul
      (hexp_meas u)).aestronglyMeasurable (max c 0) (ae_of_all _ (hprod_le u hu))
  have hHS : ∀ u ∈ Icc 0 t, 0 ≤ H u ∧ H u ≤ max c 0 * S u := by
    intro u hu
    refine ⟨integral_nonneg fun ω => mul_nonneg (h.rate_nonneg _ _) (exp_pos _).le, ?_⟩
    rw [hSexp u hu.1, ← integral_const_mul]
    refine integral_mono (hrexp_int u hu.1) ((hexp_int u hu.1).const_mul _) fun ω => ?_
    exact mul_le_mul_of_nonneg_right ((h.rate_le _ _).trans (le_max_left _ _)) (exp_pos _).le
  have hS : ∀ s ∈ Icc 0 t, S s = 1 - ∫ u in 0..s, H u := by
    intro s hs
    have hs0 := hs.1
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) s)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have hFi : Integrable (fun p : Ω × ℝ =>
        r (Y p.1) p.2 * exp (-integratedIntensity (r (Y p.1)) p.2))
        (μ.prod (volume.restrict (Ioc 0 s))) := by
      refine Integrable.of_bound hF.aestronglyMeasurable (max c 0) ?_
      have hmeas : MeasurableSet {p : Ω × ℝ |
          ‖r (Y p.1) p.2 * exp (-integratedIntensity (r (Y p.1)) p.2)‖ ≤ max c 0} :=
        measurableSet_le hF.norm measurable_const
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hmeas).2 (ae_of_all _ fun ω => ?_)
      exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => hprod_le u hu.1.le ω)
    have hpath : ∀ ω, exp (-integratedIntensity (r (Y ω)) s) =
        1 - ∫ u in Ioc 0 s, r (Y ω) u * exp (-integratedIntensity (r (Y ω)) u) := by
      intro ω
      rw [← intervalIntegral.integral_of_le hs0]
      exact exp_neg_integral_eq_one_sub_integral (h.intervalIntegrable_rate _ 0 s)
    rw [hSexp s hs0]
    simp_rw [hpath]
    rw [integral_sub (integrable_const 1) hFi.integral_prod_left, integral_const, probReal_univ,
      one_smul, integral_integral_swap (f := fun (ω : Ω) (u : ℝ) =>
        r (Y ω) u * exp (-integratedIntensity (r (Y ω)) u)) hFi,
      intervalIntegral.integral_of_le hs0]
  have hHmeas : Measurable H := (hF.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hHi : IntervalIntegrable H volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hHmeas.aestronglyMeasurable (max c 0)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_))
    obtain ⟨h1, h2⟩ := hHS u (Ioc_subset_Icc_self hu)
    have hS1 : S u ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    calc H u ≤ max c 0 * S u := h2
      _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left hS1 hc0
      _ = max c 0 := mul_one _
  refine (survival_eq_exp_neg_integral_hazard hc0 ht hHi hHS hS).trans ?_
  congr 2
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht] at hu
  exact congrArg (· / S u) (hHind u hu.1).symm

end IsCoxConstruction

/-! ### Laplace transform of the standardized distance on survival -/

/-- **Survival-restricted Laplace transform.** For a random variable `Z` and an event `A`,
`M(s) = E[e^{-s Z} 𝟙_A]`: the moment-generating function of `-Z` under `μ` restricted to `A`.
For a process `Z_t` and a random time `T`, `A = {T > t}` gives `𝓜_t(s) = E[e^{-s Z_t} 𝟙{T > t}]`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eq. (30). -/
noncomputable def survivalMGF (μ : Measure Ω) (Z : Ω → ℝ) (A : Set Ω) (s : ℝ) : ℝ :=
  mgf (fun ω => -Z ω) (μ.restrict A) s

/-- **Survival-restricted Laplace transform as an integral.** `M(s) = ∫_A e^{-s Z} dμ`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eq. (30). -/
theorem survivalMGF_eq (μ : Measure Ω) (Z : Ω → ℝ) (A : Set Ω) (s : ℝ) :
    survivalMGF μ Z A s = ∫ ω in A, exp (-s * Z ω) ∂μ := by
  simp only [survivalMGF, mgf, mul_neg, neg_mul]

/-- **The transform at zero is the survival probability.** `M(0) = Pr(A)`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eqs. (30)–(31). -/
theorem survivalMGF_zero (μ : Measure Ω) (Z : Ω → ℝ) (A : Set Ω) :
    survivalMGF μ Z A 0 = μ.real A := by
  rw [survivalMGF, mgf_zero']
  simp [Measure.real]

/-- **Distribution function from the transform at zero.** For a probability measure and a
measurable event `A = {T₀ > t}`, `Pr(T₀ ≤ t) = Pr(Aᶜ) = 1 - M(0)`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eq. (31). -/
theorem measureReal_compl_eq_one_sub_survivalMGF_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - survivalMGF μ Z A 0 := by
  rw [survivalMGF_zero, measureReal_compl hA, probReal_univ]

/-- **Conditional moments from derivatives of the transform.** If `E[e^{ε |Z|} 𝟙_A] < ∞` for
some `ε > 0` (that is, `0` is interior to the set of `s` for which `e^{-s Z} 𝟙_A` is
integrable), then for every
`k`, `∂_s^k M(0) / M(0) = E[(-Z)^k 𝟙_A] / Pr(A)`, the conditional moment `E[(-Z)^k | A]`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 4, Eqs. (32)–(34). -/
theorem iteratedDeriv_survivalMGF_zero_div {μ : Measure Ω} {Z : Ω → ℝ} {A : Set Ω}
    (h0 : 0 ∈ interior (integrableExpSet (fun ω => -Z ω) (μ.restrict A))) (k : ℕ) :
    iteratedDeriv k (survivalMGF μ Z A) 0 / survivalMGF μ Z A 0 =
      (∫ ω in A, (-Z ω) ^ k ∂μ) / μ.real A := by
  have h1 : survivalMGF μ Z A = mgf (fun ω => -Z ω) (μ.restrict A) := rfl
  rw [h1, iteratedDeriv_mgf_zero h0 k, ← h1, survivalMGF_zero]
  simp only [Pi.pow_apply]

end Cox

end ProbabilityTheory
