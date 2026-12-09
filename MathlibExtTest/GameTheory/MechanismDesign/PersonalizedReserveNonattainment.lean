/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue
import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveFactorTwo
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # A regular law without a monopoly price

The law of `(2 + 2√(1 - U)) / U`, `U` uniform on `(0, 1]`, accepts the price `p` with
probability `1` for `p ≤ 2` and `4 (p - 1) / p²` for `p > 2`. Its raw revenue curve is
`2 + 2√(1 - q)` on `(0, 1]`, which is concave, so the law is regular in the raw sense
(`isRegular_noMonopoly`). Its density `4 (p - 2) / p³` on `[2, ∞)` vanishes at the bottom of the
support, so it lies just outside the strictly-positive-density setting of Hartline and Roughgarden
(EC 2009, §2).

Posting `p` earns `p · P(v ≥ p) < 4` for every `p`, and the supremum `4` is approached as
`p → ∞` (`mul_acceptProb_noMonopoly_lt_four`, `isLUB_mul_acceptProb_noMonopoly`), so no monopoly
price exists. The supremum is the right limit `4` of the revenue curve at quantile `0`, while the
curve itself is `0` at `0` (`tendsto_revenueCurve_noMonopoly`).

With one such bidder, the canonical anonymous-reserve revenue (`anonymousReserveRevenue`, which
for one bidder is the eager auction's receipt) is `r · P(v ≥ r)` at each reserve `r ≥ 0`. It never
reaches the benchmark `anonymousReserveBenchmark = 4` (`anonymousReserveRevenue_noMonopoly_lt`,
`anonymousReserveBenchmark_noMonopoly`). A reserve guarantee for arbitrary regular laws must
therefore be stated against the benchmark (or with an `ε`), not with an attained monopoly
reserve.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (interimAlloc interimPayment
  truthfulUtility IsIncentiveCompatibleOn)

namespace MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment

/-- The upper quantile function of the law. -/
noncomputable def qf (u : ℝ) : ℝ := (2 + 2 * √(1 - u)) / u

theorem measurable_qf : Measurable qf :=
  (measurable_const.add (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (measurable_const.sub measurable_id)))).div measurable_id

/-- The law of `qf U` for `U` uniform on `(0, 1]`. -/
noncomputable def noMonopoly : Measure ℝ := (volume.restrict (Ioc (0 : ℝ) 1)).map qf

theorem noMonopoly_apply {s : Set ℝ} (hs : MeasurableSet s) :
    noMonopoly s = volume (qf ⁻¹' s ∩ Ioc 0 1) := by
  rw [noMonopoly, Measure.map_apply measurable_qf hs, Measure.restrict_apply (measurable_qf hs)]

instance : IsProbabilityMeasure noMonopoly :=
  ⟨by rw [noMonopoly_apply MeasurableSet.univ, preimage_univ, univ_inter]; simp⟩

theorem two_le_qf {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : 2 ≤ qf u := by
  unfold qf
  rw [le_div_iff₀ hu.1]
  have := Real.sqrt_nonneg (1 - u)
  linarith [hu.2]

theorem noMonopoly_Iio_zero : noMonopoly (Iio 0) = 0 := by
  rw [noMonopoly_apply measurableSet_Iio]
  have : qf ⁻¹' Iio 0 ∩ Ioc 0 1 = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and]
    intro h hu
    linarith [two_le_qf hu]
  rw [this, measure_empty]

/-- **Key equivalence.** For `u ∈ (0, 1]` and `p ≥ 2`: `p ≤ qf u ↔ u ≤ 4 (p - 1) / p²`. -/
theorem le_qf_iff {u p : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hp : 2 ≤ p) :
    p ≤ qf u ↔ u ≤ 4 * (p - 1) / p ^ 2 := by
  have hu0 := hu.1
  have hp0 : 0 < p := by linarith
  set s := √(1 - u) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 - u := Real.sq_sqrt (by linarith [hu.2])
  unfold qf
  rw [le_div_iff₀ hu0, le_div_iff₀ (by positivity)]
  constructor
  · intro h
    by_cases hpu : p * u ≤ 2
    · nlinarith
    · push Not at hpu
      have h1 : (p * u - 2) ^ 2 ≤ (2 * s) ^ 2 := by
        have h2 : 0 ≤ p * u - 2 := by linarith
        nlinarith
      nlinarith
  · intro h
    by_cases hpu : p * u ≤ 2
    · linarith
    · push Not at hpu
      by_contra hc
      push Not at hc
      have h1 : 2 * s < p * u - 2 := by linarith
      have h2 := mul_self_lt_mul_self (by positivity : 0 ≤ 2 * s) h1
      nlinarith

/-- **Acceptance probabilities.** -/
theorem acceptProb_noMonopoly (p : ℝ) :
    acceptProb noMonopoly p = if p ≤ 2 then 1 else 4 * (p - 1) / p ^ 2 := by
  unfold acceptProb
  rw [measureReal_def, noMonopoly_apply measurableSet_Ici]
  split
  · next hp =>
    have : qf ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ici, and_iff_right_iff_imp]
      exact fun hu => hp.trans (two_le_qf hu)
    rw [this]; simp
  · next hp =>
    push Not at hp
    have hc1 : 4 * (p - 1) / p ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (p - 2)]
    have : qf ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 (4 * (p - 1) / p ^ 2) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc]
      constructor
      · rintro ⟨h, hu0, hu1⟩
        exact ⟨hu0, (le_qf_iff ⟨hu0, hu1⟩ hp.le).mp h⟩
      · rintro ⟨hu0, hu⟩
        exact ⟨(le_qf_iff ⟨hu0, hu.trans hc1⟩ hp.le).mpr hu, hu0, hu.trans hc1⟩
    have hc0 : 0 ≤ 4 * (p - 1) / p ^ 2 := by
      apply div_nonneg <;> nlinarith
    rw [this, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0]

theorem quantilePrice_noMonopoly {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice noMonopoly q = qf q := by
  have hset : {v | q ≤ acceptProb noMonopoly v} = Iic (qf q) := by
    ext v
    change q ≤ acceptProb noMonopoly v ↔ v ≤ qf q
    rw [acceptProb_noMonopoly]
    split
    · next hv => exact ⟨fun _ => hv.trans (two_le_qf hq), fun _ => hq.2⟩
    · next hv =>
      push Not at hv
      exact (le_qf_iff hq hv.le).symm
  rw [quantilePrice, hset, csSup_Iic]

theorem revenueCurve_noMonopoly {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    revenueCurve noMonopoly q = 2 + 2 * √(1 - q) := by
  rw [revenueCurve, quantilePrice_noMonopoly hq, qf]
  field_simp [hq.1.ne']

/-- **The law is regular**: its raw revenue curve `2 + 2√(1 - q)` is concave on `(0, 1]`. -/
theorem isRegular_noMonopoly : IsRegular noMonopoly := by
  have hconc : ConcaveOn ℝ (Ioc (0 : ℝ) 1) (fun q => 2 + 2 * √(1 - q)) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hX : 0 ≤ 1 - x := by linarith [hx.2]
    have hY : 0 ≤ 1 - y := by linarith [hy.2]
    have hsx := Real.sq_sqrt hX
    have hsy := Real.sq_sqrt hY
    have hx0 := Real.sqrt_nonneg (1 - x)
    have hy0 := Real.sqrt_nonneg (1 - y)
    have harg : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination -hab
    have key : a * √(1 - x) + b * √(1 - y) ≤ √(1 - (a * x + b * y)) := by
      rw [harg, Real.le_sqrt (by positivity) (by positivity)]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√(1 - x) - √(1 - y)))]
    nlinarith
  exact hconc.congr fun q hq => (revenueCurve_noMonopoly hq).symm

/-- **Posted prices never earn the supremum.** -/
theorem mul_acceptProb_noMonopoly_lt_four (p : ℝ) : p * acceptProb noMonopoly p < 4 := by
  rw [acceptProb_noMonopoly]
  split
  · next hp => linarith
  · next hp =>
    push Not at hp
    have hp0 : 0 < p := by linarith
    rw [show p * (4 * (p - 1) / p ^ 2) = 4 - 4 / p by field_simp]
    have : 0 < 4 / p := by positivity
    linarith

/-- **The supremum of posted-price revenue is `4`.** -/
theorem isLUB_mul_acceptProb_noMonopoly :
    IsLUB (range fun p => p * acceptProb noMonopoly p) 4 := by
  refine ⟨by rintro _ ⟨p, rfl⟩; exact (mul_acceptProb_noMonopoly_lt_four p).le, fun b hb => ?_⟩
  by_contra hlt
  push Not at hlt
  set p := 2 + 4 / (4 - b) with hpdef
  have h4b : 0 < 4 - b := by linarith
  have hp2 : 2 < p := by rw [hpdef]; have : 0 < 4 / (4 - b) := by positivity
                         linarith
  have hp0 : 0 < p := by linarith
  have hval : p * acceptProb noMonopoly p = 4 - 4 / p := by
    rw [acceptProb_noMonopoly, ite_eq_right (not_le.mpr hp2)]
    field_simp
  have hlt' : 4 / p < 4 - b := by
    rw [div_lt_iff₀ hp0]
    have : 4 < (4 - b) * p := by
      rw [hpdef, mul_add, mul_div_cancel₀ _ h4b.ne']
      nlinarith
    linarith
  have := hb ⟨p, rfl⟩
  linarith

/-- **No monopoly price exists.** -/
theorem not_exists_monopolyPrice_noMonopoly :
    ¬ ∃ p, ∀ p', p' * acceptProb noMonopoly p' ≤ p * acceptProb noMonopoly p := by
  rintro ⟨p, hp⟩
  have hub : p * acceptProb noMonopoly p ∈
      upperBounds (range fun p => p * acceptProb noMonopoly p) := by
    rintro _ ⟨p', rfl⟩; exact hp p'
  have h := isLUB_mul_acceptProb_noMonopoly.2 hub
  linarith [mul_acceptProb_noMonopoly_lt_four p]

/-- The revenue curve tends to `4` at quantile `0` (while `revenueCurve noMonopoly 0 = 0`). -/
theorem tendsto_revenueCurve_noMonopoly :
    Tendsto (revenueCurve noMonopoly) (𝓝[>] 0) (𝓝 4) := by
  have hc : Tendsto (fun q : ℝ => 2 + 2 * √(1 - q)) (𝓝[>] 0) (𝓝 4) := by
    have : Continuous (fun q : ℝ => 2 + 2 * √(1 - q)) := by fun_prop
    have h := this.continuousAt (x := 0)
    have h0 : (2 : ℝ) + 2 * √(1 - 0) = 4 := by norm_num
    rw [ContinuousAt, h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  exact (revenueCurve_noMonopoly ⟨hq.1, hq.2.le⟩).symm

/-! ### One bidder: reserve auctions approach but never attain the benchmark -/

theorem reserveReceipt_fin_one {r : ℝ} (hr : 0 ≤ r) (b : Fin 1 → ℝ) :
    reserveReceipt r b = if r ≤ b 0 then r else 0 := by
  have hw : vickreyWinner b = 0 := Subsingleton.elim _ _
  have hp : vickreyPrice b = 0 :=
    QuasilinearMechanism.vickreyPrice_eq_zero_of_forall_eq_zero b
      (fun j hj => absurd (Subsingleton.elim j _) hj)
  rw [reserveReceipt_eq, hw, hp, max_eq_left hr]

theorem anonymousReserveRevenue_noMonopoly {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue (fun _ : Fin 1 => noMonopoly) r =
      ENNReal.ofReal (r * acceptProb noMonopoly r) := by
  have hind : (fun b : Fin 1 → ℝ => ENNReal.ofReal (reserveReceipt r b)) =
      {b : Fin 1 → ℝ | r ≤ b 0}.indicator (fun _ => ENNReal.ofReal r) := by
    funext b
    rw [reserveReceipt_fin_one hr]
    by_cases h : r ≤ b 0 <;> simp [indicator, h]
  rw [anonymousReserveRevenue, hind,
    lintegral_indicator_const (measurableSet_le measurable_const (measurable_pi_apply 0)),
    PersonalizedReserve.measure_pi_le_eval, ← ofReal_measureReal, ← ENNReal.ofReal_mul hr]
  rfl

/-- **Every reserve falls short of the benchmark.** -/
theorem anonymousReserveRevenue_noMonopoly_lt {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue (fun _ : Fin 1 => noMonopoly) r < 4 := by
  rw [anonymousReserveRevenue_noMonopoly hr]
  have := mul_acceptProb_noMonopoly_lt_four r
  rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr this

/-- **The anonymous-reserve benchmark is `4`.** -/
theorem anonymousReserveBenchmark_noMonopoly :
    anonymousReserveBenchmark (fun _ : Fin 1 => noMonopoly) = 4 := by
  apply le_antisymm
  · exact iSup₂_le fun r hr => (anonymousReserveRevenue_noMonopoly_lt hr).le
  · refine le_of_forall_lt fun c hc => ?_
    have hc' : c.toReal < 4 := by
      have hct : c ≠ ⊤ := ne_top_of_lt hc
      rw [← ENNReal.ofReal_toReal hct, show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hc
      exact hc
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (lt_isLUB_iff isLUB_mul_acceptProb_noMonopoly).mp hc'
    have hp0 : 0 ≤ p := by
      by_contra h
      push Not at h
      have : p * acceptProb noMonopoly p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h.le (acceptProb_nonneg p)
      linarith [ENNReal.toReal_nonneg (a := c)]
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun r (_ : r ∈ Ici (0 : ℝ)) =>
      anonymousReserveRevenue (fun _ : Fin 1 => noMonopoly) r) p hp0)
    rw [anonymousReserveRevenue_noMonopoly hp0]
    have hct : c ≠ ⊤ := ne_top_of_lt hc
    rw [← ENNReal.ofReal_toReal hct]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hp

/-- **No reserve attains the benchmark.** -/
example : ∀ r, 0 ≤ r → anonymousReserveRevenue (fun _ : Fin 1 => noMonopoly) r <
    anonymousReserveBenchmark (fun _ : Fin 1 => noMonopoly) := fun r hr => by
  rw [anonymousReserveBenchmark_noMonopoly]
  exact anonymousReserveRevenue_noMonopoly_lt hr

/-! ### The supremum guarantee on the nonattainment law -/

private noncomputable abbrev ν1 : Fin 1 → Measure ℝ := fun _ => noMonopoly

private lemma h0ν1 : ∀ i, ν1 i (Iio 0) = 0 := fun _ => noMonopoly_Iio_zero

private lemma hregν1 : ∀ i, IsRegular (ν1 i) := fun _ => isRegular_noMonopoly

/-- One-bidder eager revenue is the anonymous-reserve revenue of its reserve. -/
theorem ofReal_eagerReserveRevenue_noMonopoly (r : Fin 1 → ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (PersonalizedReserve.eagerReserveRevenue (Measure.pi ν1) r) =
      anonymousReserveRevenue ν1 (r 0) := by
  have hr' : r = fun _ => r 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [PersonalizedReserve.ofReal_eagerReserveRevenue_of_isRegular ν1 h0ν1 hregν1 hr, hr']
  exact PersonalizedReserve.lintegral_anonymousReserve_pay_eq ν1 (hr 0)

/-- **No reserve vector attains `4`.** -/
theorem eagerReserveRevenue_noMonopoly_lt (r : Fin 1 → ℝ) (hr : 0 ≤ r) :
    PersonalizedReserve.eagerReserveRevenue (Measure.pi ν1) r < 4 := by
  have h := anonymousReserveRevenue_noMonopoly_lt (hr 0)
  rw [← ofReal_eagerReserveRevenue_noMonopoly r hr] at h
  rwa [ENNReal.ofReal_lt_iff_lt_toReal (PersonalizedReserve.eagerReserveRevenue_nonneg hr)
    (by norm_num), ENNReal.toReal_ofNat] at h

/-- **The personalized-reserve benchmark is `4`**, a supremum that no reserve attains. -/
theorem personalizedReserveBenchmark_noMonopoly :
    PersonalizedReserve.personalizedReserveBenchmark (Measure.pi ν1) = 4 := by
  have hPR := PersonalizedReserve.isLUB_personalizedReserveBenchmark_of_isRegular ν1 h0ν1 hregν1
  have hAR := PersonalizedReserve.ofReal_anonymousReserveBenchmark_eq_canonical_of_isRegular ν1
    h0ν1 hregν1
  rw [show anonymousReserveBenchmark ν1 = 4 from anonymousReserveBenchmark_noMonopoly,
    show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num] at hAR
  have hAR0 : 0 ≤ PersonalizedReserve.anonymousReserveBenchmark (Measure.pi ν1) :=
    (PersonalizedReserve.eagerReserveRevenue_nonneg (r := fun _ => (0 : ℝ)) fun _ => le_rfl).trans
      ((PersonalizedReserve.isLUB_anonymousReserveBenchmark_of_isRegular ν1 h0ν1 hregν1).1
        ⟨⟨0, le_rfl⟩, rfl⟩)
  have hAR4 : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi ν1) = 4 :=
    (ENNReal.ofReal_eq_ofReal_iff hAR0 (by norm_num)).mp hAR
  refine le_antisymm (hPR.2 ?_) ?_
  · rintro _ ⟨r, rfl⟩
    exact (eagerReserveRevenue_noMonopoly_lt r r.2).le
  · rw [← hAR4]
    exact PersonalizedReserve.anonymousReserveBenchmark_le_personalized_of_isRegular ν1 h0ν1
      hregν1

/-- **The supremum guarantee without a monopoly price.** For the nonattainment law no exact
monopoly price exists and every reserve earns strictly less than the benchmark `PR = 4`, yet
every mechanism of the general class earns at most `2 · PR = 8`, and for every `ε > 0` some
actual reserve `r` gives `OPT ≤ 2 · Rev(r) + ε`. -/
example {p x : (Fin 1 → ℝ) → Fin 1 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν1))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν1) p i)
      (interimPayment (Measure.pi ν1) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν1) p i)
      (interimPayment (Measure.pi ν1) x i) 0) :
    (¬ ∃ p₀, ∀ p', p' * acceptProb noMonopoly p' ≤ p₀ * acceptProb noMonopoly p₀) ∧
    (∀ r : Fin 1 → ℝ, 0 ≤ r → PersonalizedReserve.eagerReserveRevenue (Measure.pi ν1) r <
      PersonalizedReserve.personalizedReserveBenchmark (Measure.pi ν1)) ∧
    ∫ t, ∑ i, x t i ∂(Measure.pi ν1) ≤ 8 ∧
    ∀ ε : ℝ, 0 < ε → ∃ r : Fin 1 → ℝ, 0 ≤ r ∧
      ∫ t, ∑ i, x t i ∂(Measure.pi ν1) ≤
        2 * PersonalizedReserve.eagerReserveRevenue (Measure.pi ν1) r + ε := by
  refine ⟨not_exists_monopolyPrice_noMonopoly, fun r hr => ?_, ?_, fun ε hε => ?_⟩
  · rw [personalizedReserveBenchmark_noMonopoly]
    exact eagerReserveRevenue_noMonopoly_lt r hr
  · have h := PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark
      ν1 h0ν1 hregν1 hpm hp hfeas hx hIC hIR
    rw [personalizedReserveBenchmark_noMonopoly] at h
    linarith
  · exact PersonalizedReserve.exists_reserve_two_mul_add ν1 h0ν1 hregν1 hpm hp hfeas hx hIC hIR hε

/-! ### Clients: actual mechanisms on a nonattainment bidder and a triangular bidder

Every hypothesis is discharged for the eager auction with arbitrary nonnegative reserves `r`, in
each of the three readings of incentive compatibility. -/

private noncomputable abbrev ν2 (θ : TriParam) : Fin 2 → Measure ℝ := ![noMonopoly, triLaw θ]

private instance (θ : TriParam) (i : Fin 2) : IsProbabilityMeasure (ν2 θ i) := by
  fin_cases i <;> simp <;> infer_instance

private lemma h0ν2 (θ : TriParam) : ∀ i, ν2 θ i (Iio 0) = 0 := fun i => by
  fin_cases i
  · exact noMonopoly_Iio_zero
  · exact triLaw_Iio_zero θ

private lemma hregν2 (θ : TriParam) : ∀ i, IsRegular (ν2 θ i) := fun i => by
  fin_cases i
  · exact isRegular_noMonopoly
  · exact isRegular_triLaw θ

/-- **Standard reading, actual mechanism.** -/
example (θ : TriParam) {r : Fin 2 → ℝ} (hr : 0 ≤ r) :
    PersonalizedReserve.eagerReserveRevenue (Measure.pi (ν2 θ)) r ≤
      2 * PersonalizedReserve.personalizedReserveBenchmark (Measure.pi (ν2 θ)) :=
  PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark _ (h0ν2 θ)
    (hregν2 θ) (PersonalizedReserve.measurable_eagerReserve_alloc r)
    PersonalizedReserve.eagerReserve_alloc_mem_Icc PersonalizedReserve.sum_eagerReserve_alloc_le_one
    (PersonalizedReserve.integrable_eagerReserve_pay_of_isRegular _ (h0ν2 θ) (hregν2 θ) hr)
    (fun i b => PersonalizedReserve.eagerReserve_isIncentiveCompatibleOn _ hr i 0 b)
    (fun i => PersonalizedReserve.eagerReserve_truthfulUtility_nonneg _ hr i 0)

/-- The eager auction's payment slices are integrable at every legal report: a payment at report
`s ≥ 0` lies in `[0, s]`. -/
theorem hasIntegrableReportSlices_eagerReserve (μ : Measure (Fin 2 → ℝ)) [IsFiniteMeasure μ]
    {r : Fin 2 → ℝ} (hr : 0 ≤ r) :
    HasIntegrableReportSlices μ (PersonalizedReserve.eagerReserve 2 r).pay (fun _ => Ici 0) := by
  intro i s hs
  refine Integrable.of_bound
    ((PersonalizedReserve.measurable_eagerReserve_pay r i).comp
      measurable_update_left).aestronglyMeasurable s
    (ae_of_all _ fun t => ?_)
  have h := PersonalizedReserve.eagerReserve_pay_mem hr (Function.update t i s) i
  rw [Function.update_self, max_eq_left (show (0 : ℝ) ≤ s from hs)] at h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **Economic reading, actual mechanism.** -/
example (θ : TriParam) {r : Fin 2 → ℝ} (hr : 0 ≤ r) :
    PersonalizedReserve.eagerReserveRevenue (Measure.pi (ν2 θ)) r ≤
      2 * PersonalizedReserve.personalizedReserveBenchmark (Measure.pi (ν2 θ)) :=
  PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark_of_slices _
    (h0ν2 θ) (hregν2 θ) (PersonalizedReserve.measurable_eagerReserve_alloc r)
    PersonalizedReserve.eagerReserve_alloc_mem_Icc PersonalizedReserve.sum_eagerReserve_alloc_le_one
    (PersonalizedReserve.integrable_eagerReserve_pay_of_isRegular _ (h0ν2 θ) (hregν2 θ) hr)
    (hasIntegrableReportSlices_eagerReserve _ hr)
    (fun i b => PersonalizedReserve.eagerReserve_isIncentiveCompatibleOn _ hr i 0 b)
    (fun i => PersonalizedReserve.eagerReserve_truthfulUtility_nonneg _ hr i 0)

/-- **Carrier reading, actual mechanism**: truthfulness on the carrier `[0, ∞)` of each law. -/
example (θ : TriParam) {r : Fin 2 → ℝ} (hr : 0 ≤ r) :
    PersonalizedReserve.eagerReserveRevenue (Measure.pi (ν2 θ)) r ≤
      2 * PersonalizedReserve.personalizedReserveBenchmark (Measure.pi (ν2 θ)) :=
  PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier _
    (h0ν2 θ) (hregν2 θ) (PersonalizedReserve.measurable_eagerReserve_alloc r)
    PersonalizedReserve.eagerReserve_alloc_mem_Icc PersonalizedReserve.sum_eagerReserve_alloc_le_one
    (PersonalizedReserve.integrable_eagerReserve_pay_of_isRegular _ (h0ν2 θ) (hregν2 θ) hr)
    (S := fun _ => Ici 0) (fun i => by rw [compl_Ici]; exact h0ν2 θ i)
    (fun i s _ t _ => PersonalizedReserve.eagerReserve_isIncentiveCompatibleOn _ hr i (min s t)
      (max s t) s ⟨min_le_left _ _, le_max_left _ _⟩ t ⟨min_le_right _ _, le_max_right _ _⟩)
    (fun i t _ => PersonalizedReserve.eagerReserve_truthfulUtility_nonneg _ hr i t)

/-- **Carrier reading with integrable slices on the carrier, actual mechanism.** -/
example (θ : TriParam) {r : Fin 2 → ℝ} (hr : 0 ≤ r) :
    PersonalizedReserve.eagerReserveRevenue (Measure.pi (ν2 θ)) r ≤
      2 * PersonalizedReserve.personalizedReserveBenchmark (Measure.pi (ν2 θ)) :=
  PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier_of_slices
    _ (h0ν2 θ) (hregν2 θ) (PersonalizedReserve.measurable_eagerReserve_alloc r)
    PersonalizedReserve.eagerReserve_alloc_mem_Icc PersonalizedReserve.sum_eagerReserve_alloc_le_one
    (PersonalizedReserve.integrable_eagerReserve_pay_of_isRegular _ (h0ν2 θ) (hregν2 θ) hr)
    (S := fun _ => Ici 0) (fun i => by rw [compl_Ici]; exact h0ν2 θ i)
    (hasIntegrableReportSlices_eagerReserve _ hr)
    (fun i s _ t _ => PersonalizedReserve.eagerReserve_isIncentiveCompatibleOn _ hr i (min s t)
      (max s t) s ⟨min_le_left _ _, le_max_left _ _⟩ t ⟨min_le_right _ _, le_max_right _ _⟩)
    (fun i t _ => PersonalizedReserve.eagerReserve_truthfulUtility_nonneg _ hr i t)

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve in
#print axioms integral_sum_payment_le_two_mul_personalizedReserveBenchmark_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve in
#print axioms integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve in
#print axioms integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_reserve_two_mul_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_reserve_two_mul_add

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_reserve_two_mul_add_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_reserve_two_mul_add_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_reserve_two_mul_add_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_reserve_two_mul_add_carrier

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment.0.MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment.personalizedReserveBenchmark_noMonopoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms personalizedReserveBenchmark_noMonopoly

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment.0.MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment.eagerReserveRevenue_noMonopoly_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eagerReserveRevenue_noMonopoly_lt

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment.0.MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment.not_exists_monopolyPrice_noMonopoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_exists_monopolyPrice_noMonopoly

end MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveNonattainment
