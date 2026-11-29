/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Waiting times with a time-varying rate, by time change of a unit exponential clock

Let `h ≥ 0` be a locally integrable rate (hazard) on `ℝ` and `τ` a starting time. The waiting
time after `τ` of an event that occurs at rate `h(t)` at time `t` is obtained from a unit
exponential clock `E` by the time change

`T = inf {t ≥ τ | E ≤ ∫_τ^t h}`,

with `T = ⊤` when the cumulative rate `∫_τ^t h` never reaches `E` (`hazardTime h τ E`, valued in
`ℝ≥0∞`; times before `0` read as `0`). For `s ≥ τ` with `s ≥ 0`, `P(T ≤ s) = 1 - exp (-∫_τ^s h)`
(`expMeasure_hazardTime_le`): `T` is the waiting time with hazard `h`. Its law has the density
`h(t) exp (-∫_τ^t h)` on `(τ, ∞)` and an atom of mass `exp (-∫_τ^∞ h)` at `⊤`
(`map_expMeasure_hazardTime`), which is positive exactly when the total rate `∫_τ^∞ h` is finite.
The atom is written with `EReal.exp`, which sends the infinite total rate `⊤` to `exp (-⊤) = 0`.

## Main definitions

* `ProbabilityTheory.hazardTime h τ e`: the first time `t ≥ τ` with `e ≤ ∫_τ^t h`, or `⊤`.

## Main results

* `hazardTime_le_ofReal_iff`: `hazardTime h τ e ≤ s ↔ τ ≤ s ∧ e ≤ ∫_τ^s h` for `s ≥ 0`.
* `measurable_hazardTime`: `hazardTime h` is jointly measurable in the start and the clock.
* `integral_mul_exp_neg_integral`: `∫_τ^s h(u) exp (-∫_τ^u h) du = 1 - exp (-∫_τ^s h)`.
* `expMeasure_hazardTime_le`, `expMeasure_hazardTime_eq_top`: the distribution function and the
  atom at `⊤` for a unit exponential clock.
* `map_expMeasure_hazardTime`: the law of the waiting time for a unit exponential clock.
* `lintegral_expMeasure_hazardTime`: the same law, as an integration formula.

## References

* P. K. Andersen, Ø. Borgan, R. D. Gill and N. Keiding, *Statistical Models Based on Counting
  Processes*, Springer (1993).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace ProbabilityTheory

/-- The **waiting time with rate `h` after `τ`** driven by the clock value `e`: the first time
`t ≥ τ` at which the cumulative rate `∫_τ^t h` reaches `e`, and `⊤` if it never does. For a
nonnegative locally integrable `h` and a unit exponential clock `e`, this is the time change
that turns `e` into the waiting time with hazard `h` (`map_expMeasure_hazardTime`). Times
before `0` are read through `ENNReal.ofReal`, as `0`. -/
def hazardTime (h : ℝ → ℝ) (τ e : ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : τ ≤ t ∧ e ≤ ∫ u in τ..t, h u), ENNReal.ofReal t

variable {h : ℝ → ℝ}

/- A locally integrable function is interval integrable on every interval. -/
lemma intervalIntegrable_of_locallyIntegrable (hi : LocallyIntegrable h volume) (a b : ℝ) :
    IntervalIntegrable h volume a b :=
  (hi.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/- For a nonnegative rate, the cumulative rate is monotone in the end point. -/
lemma integral_mono_right_of_nonneg (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    (τ : ℝ) {t s : ℝ} (hts : t ≤ s) : ∫ u in τ..t, h u ≤ ∫ u in τ..s, h u := by
  have hII := intervalIntegrable_of_locallyIntegrable hi
  rw [← intervalIntegral.integral_add_adjacent_intervals (hII τ t) (hII t s)]
  linarith [intervalIntegral.integral_nonneg (μ := volume) hts fun u _ => hh u]

/-- **Galois connection of the time change**: for `s ≥ 0`, the waiting time is at most `s` iff
`s` comes after the start and the cumulative rate up to `s` reaches the clock value. -/
theorem hazardTime_le_ofReal_iff (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    {τ e s : ℝ} (hs : 0 ≤ s) :
    hazardTime h τ e ≤ ENNReal.ofReal s ↔ τ ≤ s ∧ e ≤ ∫ u in τ..s, h u := by
  constructor
  · intro hT
    by_contra hcon
    -- every admissible time is at least `s + δ` for some `δ > 0`
    obtain ⟨δ, hδ, hadm⟩ : ∃ δ > 0, ∀ t, τ ≤ t → e ≤ ∫ u in τ..t, h u → s + δ ≤ t := by
      by_cases hτs : τ ≤ s
      · have hlt : ∫ u in τ..s, h u < e := by
          by_contra hle; exact hcon ⟨hτs, not_lt.1 hle⟩
        have hcont : ContinuousAt (fun t => ∫ u in τ..t, h u) s :=
          (intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hi)
            τ).continuousAt
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hlt))
        refine ⟨δ, hδ, fun t _ het => ?_⟩
        by_contra hts
        push Not at hts
        rcases le_or_gt t s with hts' | hts'
        · exact absurd (het.trans (integral_mono_right_of_nonneg hh hi τ hts')) (not_le.2 hlt)
        · have : dist t s < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
          exact absurd het (not_le.2 (hball this))
      · push Not at hτs
        exact ⟨τ - s, by linarith, fun t ht _ => by linarith⟩
    have hge : ENNReal.ofReal (s + δ) ≤ hazardTime h τ e :=
      le_iInf₂ fun t ht => ENNReal.ofReal_le_ofReal (hadm t ht.1 ht.2)
    have hlt : ENNReal.ofReal s < ENNReal.ofReal (s + δ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    exact absurd (hT.trans_lt hlt) (not_lt.2 hge)
  · rintro ⟨hτs, hes⟩
    exact iInf₂_le s ⟨hτs, hes⟩

/-- The waiting time is `⊤` iff the cumulative rate stays below the clock value forever. -/
theorem hazardTime_eq_top_iff {τ e : ℝ} :
    hazardTime h τ e = ⊤ ↔ ∀ t, τ ≤ t → ∫ u in τ..t, h u < e := by
  simp only [hazardTime, iInf_eq_top, ENNReal.ofReal_ne_top, imp_false, not_and, not_le]

/-- The waiting time never comes before the start: `τ ≤ hazardTime h τ e`. -/
theorem ofReal_le_hazardTime {τ e : ℝ} : ENNReal.ofReal τ ≤ hazardTime h τ e :=
  le_iInf₂ fun _ ht => ENNReal.ofReal_le_ofReal ht.1

/-- The time change is jointly measurable in the start `τ` and the clock value `e`. -/
theorem measurable_hazardTime (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume) :
    Measurable fun p : ℝ × ℝ => hazardTime h p.1 p.2 := by
  refine measurable_of_Iic fun a => ?_
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  have hset : (fun p : ℝ × ℝ => hazardTime h p.1 p.2) ⁻¹' Iic a =
      {p | p.1 ≤ a.toReal} ∩ {p | p.2 ≤ ∫ u in p.1..a.toReal, h u} := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
    rw [← ENNReal.ofReal_toReal ha, hazardTime_le_ofReal_iff hh hi ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha]
  rw [hset]
  have hcont : Continuous fun τ => ∫ u in τ..a.toReal, h u := by
    have := (intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hi)
      a.toReal).neg
    refine this.congr fun τ => ?_
    simp [intervalIntegral.integral_symm τ]
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd (hcont.measurable.comp measurable_fst))

/-- **The density of the waiting time integrates to the distribution function**:
`∫_τ^s h(u) exp (-∫_τ^u h) du = 1 - exp (-∫_τ^s h)` (a fundamental theorem of calculus for the
absolutely continuous function `u ↦ exp (-∫_τ^u h)`). -/
theorem integral_mul_exp_neg_integral (hi : LocallyIntegrable h volume) (τ s : ℝ) :
    ∫ u in τ..s, h u * Real.exp (-∫ v in τ..u, h v) = 1 - Real.exp (-∫ v in τ..s, h v) := by
  set H : ℝ → ℝ := fun u => ∫ v in τ..u, h v with hH
  have hII := intervalIntegrable_of_locallyIntegrable hi
  have hHac : AbsolutelyContinuousOnInterval H τ s :=
    (hII τ s).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  -- `-H` maps `[τ, s]` into a bounded interval, on which `exp` is Lipschitz
  obtain ⟨M, hM⟩ : ∃ M, ∀ u ∈ uIcc τ s, ‖-H u‖ ≤ M :=
    isCompact_uIcc.exists_bound_of_continuousOn
      ((intervalIntegral.continuous_primitive hII τ).neg.continuousOn)
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-M) M) isCompact_Icc
  have hFac : AbsolutelyContinuousOnInterval (fun u => Real.exp (-H u)) τ s := by
    have := hK.comp_absolutelyContinuousOnInterval (g := fun u => -H u)
      (fun u hu => by
        have := hM u hu
        rw [Real.norm_eq_abs, abs_le] at this
        exact ⟨this.1, this.2⟩) hHac.neg
    exact this
  have hderiv : ∀ᵐ u, deriv (fun u => Real.exp (-H u)) u = -(h u * Real.exp (-H u)) := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi] with u hu
    have hd : HasDerivAt (fun u => Real.exp (-H u)) (Real.exp (-H u) * -h u) u :=
      (hu τ).neg.exp
    rw [hd.deriv]
    ring
  have hftc := hFac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae (hderiv.mono fun u hu _ => hu),
    intervalIntegral.integral_neg] at hftc
  have hH0 : H τ = 0 := intervalIntegral.integral_same
  simp only [hH0, neg_zero, Real.exp_zero] at hftc
  linarith

/- The cumulative rate `∫_τ^s h`, for `τ ≤ s`, is the lower integral of `h` over `(τ, s]`. -/
lemma ofReal_integral_eq_lintegral (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    {τ s : ℝ} (hτs : τ ≤ s) :
    ENNReal.ofReal (∫ u in τ..s, h u) = ∫⁻ u in Ioc τ s, ENNReal.ofReal (h u) := by
  rw [intervalIntegral.integral_of_le hτs, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_of_locallyIntegrable hi τ s).1) (ae_of_all _ fun u => hh u)]

/- The density `h(t) exp (-∫_τ^t h)` of the waiting time integrates to `1 - exp (-∫_τ^s h)`
over `(τ, s]`. -/
private lemma lintegral_Ioc_density (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    {τ s : ℝ} (hτs : τ ≤ s) :
    ∫⁻ t in Ioc τ s, ENNReal.ofReal (h t * Real.exp (-∫ u in τ..t, h u)) =
      ENNReal.ofReal (1 - Real.exp (-∫ u in τ..s, h u)) := by
  have hint : IntegrableOn (fun t => h t * Real.exp (-∫ u in τ..t, h u)) (Ioc τ s) := by
    have hcont : ContinuousOn (fun t => Real.exp (-∫ u in τ..t, h u)) (Icc τ s) :=
      ((intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hi)
        τ).neg.rexp).continuousOn
    exact ((hi.integrableOn_isCompact isCompact_Icc).mul_continuousOn hcont
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t => mul_nonneg (hh t) (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hτs, integral_mul_exp_neg_integral hi]

/-! ### The law of the waiting time -/

/- The distribution function of the unit exponential law. -/
private lemma expMeasure_one_Iic (x : ℝ) :
    expMeasure 1 (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-x) else 0) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [← ofReal_measureReal, ← cdf_eq_real, cdf_expMeasure_eq one_pos, one_mul]

/- The unit exponential law has no atoms. -/
private lemma expMeasure_one_singleton (x : ℝ) : expMeasure 1 {x} = 0 :=
  (withDensity_absolutelyContinuous _ _) (measure_singleton x)

/- The upper tail of the unit exponential law, `P(E > x) = exp (-x)` for `x ≥ 0`. -/
private lemma expMeasure_one_Ioi {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_one_Iic]
  simp only [hx, ↓reduceIte]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-x))]
  congr 1
  ring

/- The waiting time is measurable as a function of the clock value. -/
lemma measurable_hazardTime_right (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    (τ : ℝ) : Measurable (hazardTime h τ) :=
  (measurable_hazardTime hh hi).comp measurable_prodMk_left

/-- **Distribution function of the waiting time**: for a unit exponential clock and
`0 ≤ s`, `P(T ≤ s) = 1 - exp (-∫_τ^s h)` if `τ ≤ s`, and `0` otherwise. -/
theorem expMeasure_hazardTime_le (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    (τ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    expMeasure 1 {e | hazardTime h τ e ≤ ENNReal.ofReal s} =
      if τ ≤ s then ENNReal.ofReal (1 - Real.exp (-∫ u in τ..s, h u)) else 0 := by
  simp_rw [hazardTime_le_ofReal_iff hh hi hs]
  split_ifs with hτs
  · simp only [hτs, true_and]
    have h0 : 0 ≤ ∫ u in τ..s, h u := intervalIntegral.integral_nonneg hτs fun u _ => hh u
    rw [show {e : ℝ | e ≤ ∫ u in τ..s, h u} = Iic (∫ u in τ..s, h u) from rfl,
      expMeasure_one_Iic]
    simp only [h0, ↓reduceIte]
  · simp [hτs]

/- The total rate `∫_τ^∞ h` is the supremum of the cumulative rates `∫_τ^(τ + n) h`. -/
private lemma lintegral_Ioi_eq_iSup (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume) (τ : ℝ) :
    ∫⁻ u in Ioi τ, ENNReal.ofReal (h u) =
      ⨆ n : ℕ, ENNReal.ofReal (∫ u in τ..τ + n, h u) := by
  have hU : Ioi τ = ⋃ n : ℕ, Ioc τ (τ + n) := by
    ext u
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hu
      obtain ⟨n, hn⟩ := exists_nat_ge (u - τ)
      exact ⟨n, hu, by linarith⟩
    · rintro ⟨n, hu, -⟩
      exact hu
  rw [hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn =>
    Ioc_subset_Ioc_right (by have := (Nat.cast_le (α := ℝ)).2 hmn; linarith))]
  refine iSup_congr fun n => ?_
  rw [ofReal_integral_eq_lintegral hh hi (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]

/-- **The atom at `⊤`**: the waiting time is infinite, i.e. the event never happens, with
probability `exp (-∫_τ^∞ h)`, which is `0` when the total rate is infinite. -/
theorem expMeasure_hazardTime_eq_top (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    (τ : ℝ) :
    expMeasure 1 {e | hazardTime h τ e = ⊤} =
      EReal.exp (-((∫⁻ u in Ioi τ, ENNReal.ofReal (h u) : ℝ≥0∞) : EReal)) := by
  set c := ∫⁻ u in Ioi τ, ENNReal.ofReal (h u) with hc
  have hsup := lintegral_Ioi_eq_iSup hh hi τ
  -- the cumulative rates are bounded by the total rate
  have hle : ∀ t, τ ≤ t → ENNReal.ofReal (∫ u in τ..t, h u) ≤ c := fun t ht => by
    rw [ofReal_integral_eq_lintegral hh hi ht]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  -- a clock value below the total rate is reached
  have hreach : ∀ e : ℝ, ENNReal.ofReal e < c → ∃ t, τ ≤ t ∧ e < ∫ u in τ..t, h u := by
    intro e he
    rw [hc, hsup] at he
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 he
    exact ⟨τ + n, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)],
      (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1⟩
  simp_rw [hazardTime_eq_top_iff]
  rcases eq_or_ne c ⊤ with hctop | hctop
  · rw [hctop]
    have : {e : ℝ | ∀ t, τ ≤ t → ∫ u in τ..t, h u < e} = ∅ := by
      ext e
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨t, ht, het⟩ := hreach e (hctop ▸ ENNReal.ofReal_lt_top)
      exact ⟨t, ht, het.le⟩
    simp [this]
  · set C := c.toReal
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    have hsub1 : Ioi C ⊆ {e : ℝ | ∀ t, τ ≤ t → ∫ u in τ..t, h u < e} := fun e he t ht =>
      lt_of_le_of_lt ((ENNReal.ofReal_le_iff_le_toReal hctop).1 (hle t ht)) he
    have hsub2 : {e : ℝ | ∀ t, τ ≤ t → ∫ u in τ..t, h u < e} ⊆ Ici C := by
      intro e he
      by_contra hlt
      rw [mem_Ici, not_le] at hlt
      have he0 : 0 < e := by simpa using he τ le_rfl
      obtain ⟨t, ht, het⟩ := hreach e (by
        rw [← ENNReal.ofReal_toReal hctop]
        exact (ENNReal.ofReal_lt_ofReal_iff (he0.trans hlt)).2 hlt)
      exact absurd (he t ht) (not_lt.2 het.le)
    have hIoi := expMeasure_one_Ioi hC0
    have hIci : expMeasure 1 (Ici C) = expMeasure 1 (Ioi C) := by
      rw [← insert_Ioi, insert_eq]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [expMeasure_one_singleton, zero_add]))
        (measure_mono subset_union_right)
    have hval : EReal.exp (-(c : EReal)) = ENNReal.ofReal (Real.exp (-C)) := by
      rw [← ENNReal.ofReal_toReal hctop, EReal.coe_ennreal_ofReal, max_eq_left hC0,
        ← EReal.coe_neg, EReal.exp_coe]
    rw [hval, ← hIoi]
    exact le_antisymm (hIci ▸ measure_mono hsub2) (measure_mono hsub1)

/-- **The law of the waiting time with rate `h`**: for a unit exponential clock, the waiting
time `hazardTime h τ E` has the density `h(t) exp (-∫_τ^t h)` on `(τ, ∞)` (pushed into `ℝ≥0∞`)
and an atom of mass `exp (-∫_τ^∞ h)` at `⊤`, the probability that the event never happens. -/
theorem map_expMeasure_hazardTime (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume)
    (τ : ℝ) :
    (expMeasure 1).map (hazardTime h τ) =
      ((volume.restrict (Ioi τ)).withDensity
        (fun t => ENNReal.ofReal (h t * Real.exp (-∫ u in τ..t, h u)))).map ENNReal.ofReal +
      EReal.exp (-((∫⁻ u in Ioi τ, ENNReal.ofReal (h u) : ℝ≥0∞) : EReal)) •
        Measure.dirac (⊤ : ℝ≥0∞) := by
  have hT := measurable_hazardTime_right hh hi τ
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set ν : Measure ℝ≥0∞ := ((volume.restrict (Ioi τ)).withDensity
        (fun t => ENNReal.ofReal (h t * Real.exp (-∫ u in τ..t, h u)))).map ENNReal.ofReal +
      EReal.exp (-((∫⁻ u in Ioi τ, ENNReal.ofReal (h u) : ℝ≥0∞) : EReal)) •
        Measure.dirac (⊤ : ℝ≥0∞) with hν
  have hfin : ∀ s : ℝ, 0 ≤ s → (expMeasure 1).map (hazardTime h τ) (Iic (ENNReal.ofReal s)) =
      ν (Iic (ENNReal.ofReal s)) := by
    intro s hs
    rw [Measure.map_apply hT measurableSet_Iic]
    change expMeasure 1 {e | hazardTime h τ e ≤ ENNReal.ofReal s} = _
    rw [expMeasure_hazardTime_le hh hi τ hs, hν, add_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic,
      indicator_of_notMem (by simp : (⊤ : ℝ≥0∞) ∉ Iic (ENNReal.ofReal s)), smul_zero, add_zero,
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Iic,
      withDensity_apply _ (ENNReal.measurable_ofReal measurableSet_Iic),
      Measure.restrict_restrict (ENNReal.measurable_ofReal measurableSet_Iic)]
    have hpre : ENNReal.ofReal ⁻¹' Iic (ENNReal.ofReal s) = Iic s := by
      ext t
      simp [ENNReal.ofReal_le_ofReal_iff hs]
    rw [hpre, Iic_inter_Ioi]
    split_ifs with hτs
    · rw [lintegral_Ioc_density hh hi hτs]
    · rw [Ioc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
  have hunion : Iic (⊤ : ℝ≥0∞) = (⋃ n : ℕ, Iic (ENNReal.ofReal n)) ∪ {⊤} := by
    ext a
    simp only [mem_Iic, le_top, true_iff, mem_union, mem_iUnion, mem_singleton_iff]
    rcases eq_or_ne a ⊤ with rfl | ha
    · exact Or.inr rfl
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ha
      exact Or.inl ⟨n, by rw [ENNReal.ofReal_natCast]; exact hn.le⟩
  have hdisj : Disjoint (⋃ n : ℕ, Iic (ENNReal.ofReal n)) {(⊤ : ℝ≥0∞)} := by
    rw [disjoint_singleton_right, mem_iUnion]
    rintro ⟨n, hn⟩
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hn)
  have hmono : Monotone fun n : ℕ => Iic (ENNReal.ofReal n) := fun m n hmn =>
    Iic_subset_Iic.2 (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hmn))
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [hunion, measure_union hdisj (measurableSet_singleton _),
      measure_union hdisj (measurableSet_singleton _), hmono.measure_iUnion,
      hmono.measure_iUnion]
    congr 1
    · exact iSup_congr fun n => hfin n n.cast_nonneg
    · rw [Measure.map_apply hT (measurableSet_singleton _)]
      change expMeasure 1 {e | hazardTime h τ e = ⊤} = _
      rw [expMeasure_hazardTime_eq_top hh hi τ, hν, add_apply, smul_apply,
        Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, mul_one,
        Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton _)]
      have hpre : ENNReal.ofReal ⁻¹' {⊤} = ∅ := by
        ext t
        simp
      rw [hpre, measure_empty, zero_add]
  · rw [← ENNReal.ofReal_toReal ha]
    exact hfin _ ENNReal.toReal_nonneg

/-- **Integration against the law of the waiting time**: for a measurable rate `h ≥ 0` that is
locally integrable and a measurable `F : ℝ≥0∞ → ℝ≥0∞`, with a unit exponential clock `E`,
`E[F(T)] = ∫_(τ, ∞) h(t) exp (-∫_τ^t h) F(t) dt + exp (-∫_τ^∞ h) F(⊤)`. -/
theorem lintegral_expMeasure_hazardTime (hh : ∀ u, 0 ≤ h u) (hm : Measurable h)
    (hi : LocallyIntegrable h volume) (τ : ℝ) {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e, F (hazardTime h τ e) ∂expMeasure 1 =
      (∫⁻ t in Ioi τ, ENNReal.ofReal (h t * Real.exp (-∫ u in τ..t, h u)) *
          F (ENNReal.ofReal t)) +
        EReal.exp (-((∫⁻ u in Ioi τ, ENNReal.ofReal (h u) : ℝ≥0∞) : EReal)) * F ⊤ := by
  have hT := measurable_hazardTime_right hh hi τ
  have hdens : Measurable fun t => ENNReal.ofReal (h t * Real.exp (-∫ u in τ..t, h u)) :=
    ENNReal.measurable_ofReal.comp (hm.mul (intervalIntegral.continuous_primitive
      (intervalIntegrable_of_locallyIntegrable hi) τ).neg.rexp.measurable)
  rw [← lintegral_map hF hT, map_expMeasure_hazardTime hh hi τ, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_map hF ENNReal.measurable_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hdens (g := fun a => F (ENNReal.ofReal a))
      (hF.comp ENNReal.measurable_ofReal),
    smul_eq_mul]
  simp only [Pi.mul_apply]

end ProbabilityTheory
