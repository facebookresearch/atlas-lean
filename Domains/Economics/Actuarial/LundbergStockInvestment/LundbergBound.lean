/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Actuarial.LundbergStockInvestment
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Lundberg bound for ruin with investment in a stock

This module proves the Lundberg-type bound for the ruin model of
`Domains.Economics.Actuarial.LundbergStockInvestment`. Claims `X 0, X 1, …` arrive at the jumps
of a Poisson process `N` of rate `λ`, the reserve is `R(t, x) = x + c t - ∑ i < N t, X i`, and an
admissible strategy holds the amount `K(t)` in a stock, which adds
`a ∫₀ᵗ K(s) ds + b ∫₀ᵗ K(s) dW(s)` to the reserve. With `h(r) = E[exp (r X 0)] - 1`, the
equation `λ h(r) = c r + a² / (2 b²)` has a unique root `rHat` in `(0, rInfinity)`, and the
infimum `Ψ*(x)` of the ruin probabilities over admissible strategies is at most
`exp (-rHat x)`.

## Main statements

* `lundberg_stock_investment'`: the root `rHat`, the bound `Ψ*(x) ≤ exp (-rHat x)` for every
  real `x`, and `ν < rHat` for every `ν > 0` with `λ h(ν) = c ν` and `exp (ν X 0)` integrable.
* `lundberg_stock_investment`: the same, with the bound for `x ≥ 0` and the comparison when
  `X 0` is integrable with `E[X 0] < c / λ`, as the source states them.

## Proof outline

* The gap `r ↦ λ h(r) - c r - a² / (2 b²)` is strictly convex where the exponential moments
  exist, negative at `0` and positive somewhere in `(0, rInfinity)`. This gives `rHat`, its
  uniqueness, and `ν < rHat`.
* The bound already holds for the constant strategy `K ≡ a / (b² rHat)`. Over a uniform time
  grid, the increments of the compound Poisson part are independent with compound Poisson laws
  (by conditioning on the counts of the Poisson process) and independent of the Brownian
  increments, and `exp (-rHat ·)` of each increment of wealth has mean one. A discrete Lundberg
  inequality for product measures bounds the probability of negative wealth at some grid time
  by `exp (-rHat x)`.
* The Brownian integral of the constant strategy `k` equals `k (W t - W 0)` almost surely at
  each time, by the Itô integral of a deterministic integrand
  (`ProbabilityTheory.itoIntegral_deterministic_eq`). Right continuity of the paths of `N` and
  continuity of the chosen Brownian integral reduce ruin at some time to ruin at some dyadic
  time.

The source stops the exponential martingale `exp (-rHat Y)` at the time of ruin; the proof here
works on time grids instead.

## References

* [J. Gaier, P. Grandits and W. Schachermayer, *Asymptotic ruin probabilities and optimal
  investment*][gaier2002asymptotic]
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace WantedExt.Economics.LundbergStockInvestmentWanted

open Actuarial.LundbergStockInvestment

/-- Left neighbourhoods of a positive extended real, pulled back to `ℝ`, form a nontrivial
filter that eventually lives in `(0, R)`. -/
private theorem comap_coe_nhdsLT_neBot_and_eventually {R : EReal} (hR : (0 : EReal) < R) :
    (comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] R)).NeBot ∧
      ∀ᶠ r : ℝ in comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] R), 0 < r ∧ (r : EReal) < R := by
  have h1 : Set.Ioo (0 : EReal) R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hR
  refine ⟨?_, ?_⟩
  · rw [comap_neBot_iff]
    intro t ht
    have : (𝓝[<] R).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hR⟩
    obtain ⟨y, hyt, hy0, hyR⟩ := nonempty_of_mem (inter_mem ht h1)
    refine ⟨y.toReal, ?_⟩
    rwa [EReal.coe_toReal (hyR.trans_le le_top).ne (ne_bot_of_gt hy0)]
  · filter_upwards [preimage_mem_comap h1] with r hr
    exact ⟨EReal.coe_pos.1 hr.1, hr.2⟩

/-- An event that holds almost surely has positive probability. -/
private theorem measure_setOf_pos_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : 0 < P {ω | p ω} := by
  rw [pos_iff_ne_zero]
  intro h0
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hp, measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2 using h2 h1
  exact IsProbabilityMeasure.ne_zero P (by simpa using hfalse)

/-- A random variable that is positive almost surely exceeds some `ε > 0` with positive
probability. -/
private theorem exists_pos_measureReal_ge_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < P.real {ω | ε ≤ Y ω} := by
  by_contra hcon
  push Not at hcon
  have hnull : ∀ n : ℕ, P {ω | 1 / ((n : ℝ) + 1) ≤ Y ω} = 0 := fun n ↦
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1
      (le_antisymm (hcon _ Nat.one_div_pos_of_nat) measureReal_nonneg)
  have hsub : {ω | 0 < Y ω} ⊆ ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ Y ω} := by
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < Y ω from hω)
    exact Set.mem_iUnion.2 ⟨n, hn.le⟩
  exact (measure_setOf_pos_of_ae hYpos).ne' (measure_mono_null hsub (measure_iUnion_null hnull))

/-- For a claim size that is positive almost surely, with exponential moments below `R` and
moment generating function blowing up at `R`, the gap `rate (M(r) - 1) - c r - C` is positive
at some `r ∈ (0, R)`. -/
private theorem exists_pos_gap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (rate c C : ℝ) (R : EReal)
    (hRate : 0 < rate) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hR : (0 : EReal) < R)
    (hExp : ∀ r : ℝ, (r : EReal) < R → Integrable (fun ω ↦ Real.exp (r * Y ω)) P)
    (hBlowup : Tendsto (fun r : ℝ ↦ mgf Y P r - 1)
      (comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] R)) atTop) :
    ∃ r : ℝ, (r : EReal) < R ∧ 0 < r ∧ c * r + C < rate * (mgf Y P r - 1) := by
  induction R using EReal.rec with
  | bot => exact absurd hR (not_lt.2 bot_le)
  | coe R₀ =>
    obtain ⟨hne, hev⟩ := comap_coe_nhdsLT_neBot_and_eventually hR
    obtain ⟨r, ⟨hr0, hrR⟩, hrbig⟩ :=
      (hev.and (hBlowup.eventually_gt_atTop ((|c| * R₀ + |C|) / rate))).exists
    refine ⟨r, hrR, hr0, ?_⟩
    have hrR' : r ≤ R₀ := (EReal.coe_lt_coe_iff.1 hrR).le
    have h1 : |c| * R₀ + |C| < rate * (mgf Y P r - 1) := by
      have := (div_lt_iff₀ hRate).1 hrbig
      linarith
    have h2 : c * r ≤ |c| * R₀ :=
      (mul_le_mul_of_nonneg_right (le_abs_self c) hr0.le).trans
        (mul_le_mul_of_nonneg_left hrR' (abs_nonneg c))
    linarith [le_abs_self C]
  | top =>
    obtain ⟨ε, hε, hp⟩ := exists_pos_measureReal_ge_of_ae_pos hYpos
    set p := P.real {ω | ε ≤ Y ω}
    have hlow : ∀ r : ℝ, 0 ≤ r → Real.exp (r * ε) * p ≤ mgf Y P r := by
      intro r hr
      have hint := hExp r (EReal.coe_lt_top r)
      calc Real.exp (r * ε) * p
          ≤ Real.exp (r * ε) * P.real {ω | Real.exp (r * ε) ≤ Real.exp (r * Y ω)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω ↦
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hr)) (measure_ne_top _ _))
              (Real.exp_pos _).le
        _ ≤ ∫ ω, Real.exp (r * Y ω) ∂P :=
            mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint _
    set A := rate * p * ε ^ 2 / 2 with hA
    have hApos : 0 < A := by positivity
    set B := |c| + rate + |C| + 1 with hB
    have hBpos : 0 < B := by positivity
    set r := B / A + 1 with hr
    have hr1 : 1 ≤ r := by
      have : 0 < B / A := div_pos hBpos hApos
      linarith
    have hAr : A * r = B + A := by
      rw [hr, mul_add, mul_div_cancel₀ _ hApos.ne', mul_one]
    refine ⟨r, EReal.coe_lt_top r, by linarith, ?_⟩
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r) hε.le)
    have hm := hlow r (by linarith)
    have hp0 : 0 ≤ p := measureReal_nonneg
    have h3 : (r * ε) ^ 2 / 2 * p ≤ mgf Y P r := by
      refine le_trans ?_ hm
      refine mul_le_mul_of_nonneg_right ?_ hp0
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hε.le]
    have h4 : A * r ^ 2 - rate ≤ rate * (mgf Y P r - 1) := by
      have : A * r ^ 2 = rate * ((r * ε) ^ 2 / 2 * p) := by rw [hA]; ring
      rw [this]
      nlinarith
    have h5 : A * r ^ 2 = (B + A) * r := by rw [← hAr]; ring
    have h6 : B * r ≤ (B + A) * r := by nlinarith
    have h7 : |c| * r + (rate + |C| + 1) ≤ B * r := by
      rw [hB]; nlinarith [abs_nonneg c, abs_nonneg C]
    have h8 : c * r ≤ |c| * r := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    linarith [le_abs_self C]

/-- Existence and uniqueness of the root `rHat ∈ (0, R)` of `rate (M(r) - 1) = c r + C`, and
`ν < rHat` for every positive root `ν` of `rate (M(ν) - 1) = c ν` with integrable `exp (ν Y)`. -/
private theorem exists_unique_root_gap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (rate c C : ℝ) (R : EReal) (hYmeas : Measurable Y)
    (hRate : 0 < rate) (hC : 0 < C) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hR : (0 : EReal) < R)
    (hExp : ∀ r : ℝ, (r : EReal) < R → Integrable (fun ω ↦ Real.exp (r * Y ω)) P)
    (hBlowup : Tendsto (fun r : ℝ ↦ mgf Y P r - 1)
      (comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] R)) atTop) :
    ∃ rHat : ℝ,
      (0 < rHat ∧ (rHat : EReal) < R ∧ rate * (mgf Y P rHat - 1) = c * rHat + C) ∧
      (∀ r : ℝ, 0 < r → (r : EReal) < R → rate * (mgf Y P r - 1) = c * r + C → r = rHat) ∧
      (∀ ν : ℝ, 0 < ν → Integrable (fun ω ↦ Real.exp (ν * Y ω)) P →
        rate * (mgf Y P ν - 1) = c * ν → ν < rHat) := by
  set I : Set ℝ := {r | (r : EReal) < R} with hI
  have hIopen : IsOpen I := isOpen_Iio.preimage continuous_coe_real_ereal
  have hIord : I.OrdConnected :=
    ⟨fun x _ y hy z hz ↦ lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy⟩
  have hIconv : Convex ℝ I := hIord.convex
  have h0I : (0 : ℝ) ∈ I := by simpa [hI] using hR
  have hsub : I ⊆ interior (integrableExpSet Y P) := interior_maximal hExp hIopen
  have hp : 0 < P {ω | 0 < Y ω} := measure_setOf_pos_of_ae hYpos
  have hM : StrictConvexOn ℝ I (mgf Y P) := by
    apply strictConvexOn_of_deriv2_pos hIconv (continuousOn_mgf.mono hsub)
    intro r hr
    rw [hIopen.interior_eq] at hr
    have hri := hsub hr
    rw [← iteratedDeriv_eq_iterate, iteratedDeriv_mgf hri]
    apply (integral_pos_iff_support_of_nonneg
      (fun ω ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hri 2)).2
    apply hp.trans_le (measure_mono ?_)
    intro ω hω
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hω)) (Real.exp_pos _).ne'
  set G : ℝ → ℝ := fun r ↦ rate * (mgf Y P r - 1) - c * r - C with hG
  have hGconv : StrictConvexOn ℝ I G := by
    refine ⟨hM.1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hlt := mul_lt_mul_of_pos_left (hM.2 hx hy hxy ha hb hab) hRate
    simp only [smul_eq_mul, hG] at hlt ⊢
    linear_combination hlt + (rate + C) * hab
  have hGcont : ContinuousOn G I :=
    ((continuousOn_const.mul ((continuousOn_mgf.mono hsub).sub continuousOn_const)).sub
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
  have hG0 : G 0 = -C := by simp [hG]
  obtain ⟨r₁, hr₁I, hr₁pos, hr₁⟩ := exists_pos_gap P Y rate c C R hRate hYpos hR hExp hBlowup
  have hGr₁ : 0 < G r₁ := by simp only [hG]; linarith
  have hIcc : Set.Icc 0 r₁ ⊆ I := hIord.out h0I hr₁I
  obtain ⟨rHat, ⟨hrHat0, hrHat1⟩, hGrHat⟩ := intermediate_value_Ioo hr₁pos.le
    (hGcont.mono hIcc) ⟨by rw [hG0]; linarith, hGr₁⟩
  have hrHatI : rHat ∈ I := hIcc ⟨hrHat0.le, hrHat1.le⟩
  have hsec : ∀ {x y : ℝ}, 0 < x → x < y → y ∈ I → (G x + C) / x < (G y + C) / y := by
    intro x y hx hxy hy
    simpa [hG0] using hGconv.secant_strict_mono_aux2 h0I hy hx hxy
  refine ⟨rHat, ⟨hrHat0, hrHatI, ?_⟩, ?_, ?_⟩
  · simp only [hG] at hGrHat; linarith
  · intro r hr0 hrI hr
    have hGr : G r = 0 := by simp only [hG]; linarith
    rcases lt_trichotomy r rHat with hlt | heq | hgt
    · have h1 := hsec hr0 hlt hrHatI
      simp only [hGr, hGrHat, zero_add] at h1
      have h2 : C / rHat < C / r := div_lt_div_of_pos_left hC hr0 hlt
      linarith
    · exact heq
    · have h1 := hsec hrHat0 hgt hrI
      simp only [hGr, hGrHat, zero_add] at h1
      have h2 : C / r < C / rHat := div_lt_div_of_pos_left hC hrHat0 hgt
      linarith
  · intro ν hν0 hνint hν
    have hνI : ν ∈ I := by
      by_contra hνI
      have hRν : R ≤ (ν : EReal) := not_lt.1 hνI
      obtain ⟨hne, hev⟩ := comap_coe_nhdsLT_neBot_and_eventually hR
      have hmono : ∀ r : ℝ, r ≤ ν → mgf Y P r ≤ mgf Y P ν := by
        intro r hr
        have hle : ∀ᵐ ω ∂P, Real.exp (r * Y ω) ≤ Real.exp (ν * Y ω) := by
          filter_upwards [hYpos] with ω hω
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr hω.le)
        have hint : Integrable (fun ω ↦ Real.exp (r * Y ω)) P := by
          refine hνint.mono'
            (by fun_prop : Measurable fun ω ↦ Real.exp (r * Y ω)).aestronglyMeasurable ?_
          filter_upwards [hle] with ω hω
          rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact integral_mono_ae hint hνint hle
      obtain ⟨r, ⟨hr0, hrR⟩, hrbig⟩ :=
        (hev.and (hBlowup.eventually_gt_atTop (mgf Y P ν - 1))).exists
      have hrν : r ≤ ν := EReal.coe_le_coe_iff.1 (hrR.le.trans hRν)
      linarith [hmono r hrν]
    have hGν : G ν = -C := by simp only [hG]; linarith
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have h1 := hsec hrHat0 hlt hνI
      simp only [hGrHat, hGν, zero_add, neg_add_cancel, zero_div] at h1
      have h2 : 0 < C / rHat := div_pos hC hrHat0
      linarith
    · rw [← heq] at hGν
      linarith

private theorem one_le_ofReal_exp_of_neg {r y : ℝ} (hr : 0 < r) (hy : y < 0) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-r * y)) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))

private theorem sum_ite_lt_succ {E : Type*} (g : E → ℝ) {n : ℕ} (v : Fin (n + 1) → E) (i : ℕ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < i + 1 then g (v j) else 0) =
      g (v 0) + ∑ j : Fin n, (if (j : ℕ) < i then g (v j.succ) else 0) := by
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ]

/-- **Discrete Lundberg inequality.** Under a product of probability laws `μ j` with
`∫ exp (-r g) dμ j ≤ 1`, the probability that the walk `y + ∑_{j < i} g (v j)` is negative at
some step `i ≤ n` is at most `exp (-r y)`. -/
private theorem pi_ruin_le {E : Type*} [MeasurableSpace E] {r : ℝ} (hr : 0 < r) {g : E → ℝ}
    (hg : Measurable g) (n : ℕ) (μ : Fin n → Measure E) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j, ∫⁻ e, ENNReal.ofReal (Real.exp (-r * g e)) ∂μ j ≤ 1) (y : ℝ) :
    Measure.pi μ {v | ∃ i ≤ n, y + ∑ j : Fin n, (if (j : ℕ) < i then g (v j) else 0) < 0} ≤
      ENNReal.ofReal (Real.exp (-r * y)) := by
  by_cases hy : y < 0
  · exact prob_le_one.trans (one_le_ofReal_exp_of_neg hr hy)
  push Not at hy
  induction n generalizing y with
  | zero =>
    have hempty : {v : Fin 0 → E |
        ∃ i ≤ 0, y + ∑ j : Fin 0, (if (j : ℕ) < i then g (v j) else 0) < 0} = ∅ := by
      ext v
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      exact fun _ _ ↦ hy
    rw [hempty, measure_empty]
    exact zero_le
  | succ n ih =>
    set T : Set (E × (Fin n → E)) := {p | ∃ i ≤ n,
      (y + g p.1) + ∑ j : Fin n, (if (j : ℕ) < i then g (p.2 j) else 0) < 0} with hT_def
    have hT : MeasurableSet T := by
      have hTeq : T = ⋃ i : ℕ, {_p | i ≤ n} ∩ {p : E × (Fin n → E) |
          (y + g p.1) + ∑ j : Fin n, (if (j : ℕ) < i then g (p.2 j) else 0) < 0} := by
        ext p
        simp [T]
      rw [hTeq]
      refine MeasurableSet.iUnion fun i ↦
        (MeasurableSet.const _).inter (measurableSet_lt ?_ measurable_const)
      refine (measurable_const.add (hg.comp measurable_fst)).add
        (Finset.measurable_sum _ fun j _ ↦ ?_)
      split_ifs
      · exact hg.comp ((measurable_pi_apply j).comp measurable_snd)
      · exact measurable_const
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hpre : {v : Fin (n + 1) → E | ∃ i ≤ n + 1,
        y + ∑ j : Fin (n + 1), (if (j : ℕ) < i then g (v j) else 0) < 0} =
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ E) 0 ⁻¹' T := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hT_def, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth, Fin.succAbove_zero]
      constructor
      · rintro ⟨i, hi, hneg⟩
        rcases i with _ | i
        · simp only [Nat.not_lt_zero, ite_false, Finset.sum_const_zero, add_zero] at hneg
          linarith
        · refine ⟨i, by omega, ?_⟩
          rw [sum_ite_lt_succ] at hneg
          linarith
      · rintro ⟨i, hi, hneg⟩
        refine ⟨i + 1, by omega, ?_⟩
        rw [sum_ite_lt_succ]
        linarith
    rw [hpre, hmp.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT]
    have hmeas : Measurable fun e ↦ ENNReal.ofReal (Real.exp (-r * g e)) := by fun_prop
    calc ∫⁻ e, Measure.pi (fun j ↦ μ (Fin.succAbove 0 j)) (Prod.mk e ⁻¹' T) ∂μ 0
        ≤ ∫⁻ e, ENNReal.ofReal (Real.exp (-r * y)) *
            ENNReal.ofReal (Real.exp (-r * g e)) ∂μ 0 := by
          refine lintegral_mono fun e ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show -r * y + -r * g e = -r * (y + g e) by ring]
          by_cases hye : y + g e < 0
          · exact prob_le_one.trans (one_le_ofReal_exp_of_neg hr hye)
          · push Not at hye
            exact ih (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ hμ _) (y + g e) hye
      _ = ENNReal.ofReal (Real.exp (-r * y)) *
            ∫⁻ e, ENNReal.ofReal (Real.exp (-r * g e)) ∂μ 0 := lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal (Real.exp (-r * y)) := mul_le_of_le_one_right zero_le (hμ 0)

/-- Disjoint blocks of an independent family are independent: if `f` is injective, the vectors
`(X (f ⟨j, l⟩))_l` indexed by `j` are independent. -/
private theorem iIndepFun_blocks {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hXmeas : ∀ i, Measurable (X i))
    (hXind : iIndepFun X P) {κ : ι → Type*} (f : (Σ j, κ j) → ℕ)
    (hf : Function.Injective f) :
    iIndepFun (fun j ω (l : κ j) ↦ X (f ⟨j, l⟩) ω) P := by
  have hflat := hXind.precomp hf
  have hmflat : ∀ p, Measurable (X (f p)) := fun p ↦ hXmeas _
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun j ↦ Measurable.of_eval fun l ↦ hXmeas (f ⟨j, l⟩))).2 ?_
  calc P.map (fun ω j (l : κ j) ↦ X (f ⟨j, l⟩) ω)
      = (P.map (fun ω (p : Σ j, κ j) ↦ X (f p) ω)).map
          (MeasurableEquiv.piCurry (fun j (_ : κ j) ↦ ℝ)) := by
        rw [Measure.map_map (MeasurableEquiv.measurable _) (Measurable.of_eval hmflat)]
        rfl
    _ = Measure.infinitePi (fun j ↦ Measure.infinitePi fun l ↦ P.map (X (f ⟨j, l⟩))) := by
        rw [hflat.map_fun_eq_infinitePi_map hmflat]
        exact Measure.infinitePi_map_piCurry (fun j l ↦ P.map (X (f ⟨j, l⟩)))
    _ = Measure.infinitePi (fun j ↦ P.map (fun ω (l : κ j) ↦ X (f ⟨j, l⟩) ω)) := by
        congr 1
        funext j
        have hinj : Function.Injective (fun l : κ j ↦ f ⟨j, l⟩) := fun l l' h ↦ by
          simpa using hf h
        exact ((hXind.precomp hinj).map_fun_eq_infinitePi_map fun l ↦ hXmeas _).symm

/-- The total of a block of `m` consecutive i.i.d. claims has the law of the total of the first
`m` claims. -/
private theorem map_sum_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hXmeas : ∀ i, Measurable (X i))
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P) (a m : ℕ) :
    P.map (fun ω ↦ ∑ l : Fin m, X (a + l) ω) = P.map (fun ω ↦ ∑ l : Fin m, X l ω) := by
  have hvec : ∀ b : ℕ, P.map (fun ω (l : Fin m) ↦ X (b + l) ω) =
      Measure.pi (fun _ : Fin m ↦ P.map (X 0)) := by
    intro b
    have hinj : Function.Injective (fun l : Fin m ↦ b + (l : ℕ)) := fun l l' h ↦
      Fin.ext (by simpa using h)
    rw [(hXind.precomp hinj).map_fun_eq_pi_map fun l ↦ (hXmeas _).aemeasurable]
    congr 1
    funext l
    exact (hXlaw _).map_eq
  have hsum : Measurable fun y : Fin m → ℝ ↦ ∑ l, y l :=
    Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l
  have h1 : (fun ω ↦ ∑ l : Fin m, X (a + l) ω) =
      (fun y : Fin m → ℝ ↦ ∑ l, y l) ∘ fun ω (l : Fin m) ↦ X (a + l) ω := rfl
  have h2 : (fun ω ↦ ∑ l : Fin m, X l ω) =
      (fun y : Fin m → ℝ ↦ ∑ l, y l) ∘ fun ω (l : Fin m) ↦ X (0 + l) ω := by
    funext ω
    simp
  rw [h1, h2, ← Measure.map_map hsum (Measurable.of_eval fun l ↦ hXmeas _),
    ← Measure.map_map hsum (Measurable.of_eval fun l ↦ hXmeas _), hvec, hvec]

private theorem sum_range_sub_sum_range {x : ℕ → ℝ} {A B : ℕ} (hAB : A ≤ B) :
    ∑ i ∈ Finset.range B, x i - ∑ i ∈ Finset.range A, x i = ∑ l : Fin (B - A), x (A + l) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  rw [Finset.sum_range_add, add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact (Fin.sum_univ_eq_sum_range (fun l ↦ x (A + l)) d).symm

/-- For fixed nondecreasing counts `c`, the block totals of i.i.d. claims are independent with
the laws of the totals of the first `c (j + 1) - c j` claims. -/
private theorem measure_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hXmeas : ∀ i, Measurable (X i))
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ}
    (c : Fin (n + 1) → ℕ) (hc : Monotone c) (s : Fin n → Set ℝ)
    (hs : ∀ j, MeasurableSet (s j)) :
    P {ω | ∀ j : Fin n, ∑ i ∈ Finset.range (c j.succ), X i ω -
        ∑ i ∈ Finset.range (c j.castSucc), X i ω ∈ s j} =
      ∏ j, (P.map fun ω ↦ ∑ l : Fin (c j.succ - c j.castSucc), X l ω) (s j) := by
  set m : Fin n → ℕ := fun j ↦ c j.succ - c j.castSucc
  let f : (Σ j : Fin n, Fin (m j)) → ℕ := fun p ↦ c p.1.castSucc + p.2
  have hf : Function.Injective f := by
    have key : ∀ p q : Σ j : Fin n, Fin (m j), p.1 < q.1 → f p < f q := by
      rintro ⟨j, l⟩ ⟨j', l'⟩ (hjj : j < j')
      have hl : (l : ℕ) < c j.succ - c j.castSucc := l.2
      have h1 : c j.succ ≤ c j'.castSucc := hc (Fin.succ_le_castSucc_iff.2 hjj)
      simp only [f]
      omega
    rintro ⟨j, l⟩ ⟨j', l'⟩ h
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · exact absurd h (key ⟨j, l⟩ ⟨j', l'⟩ hjj).ne
    · have : l = l' := Fin.ext (by simpa [f] using h)
      rw [this]
    · exact absurd h (key ⟨j', l'⟩ ⟨j, l⟩ hjj).ne'
  have hblk := (iIndepFun_blocks hXmeas hXind f hf).comp
    (fun j (y : Fin (m j) → ℝ) ↦ ∑ l, y l)
    (fun j ↦ Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l)
  have hset : {ω | ∀ j : Fin n, ∑ i ∈ Finset.range (c j.succ), X i ω -
        ∑ i ∈ Finset.range (c j.castSucc), X i ω ∈ s j} =
      ⋂ j, (fun ω ↦ ∑ l : Fin (m j), X (c j.castSucc + l) ω) ⁻¹' s j := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun j ↦ ?_
    rw [sum_range_sub_sum_range (hc j.castSucc_le_succ)]
  rw [hset, hblk.meas_iInter]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_sum_shift hXmeas hXind hXlaw (c j.castSucc) (m j),
      Measure.map_apply (Finset.measurable_sum _ fun l _ ↦ hXmeas _) (hs j)]
  · exact fun j ↦ ⟨s j, hs j, rfl⟩

/-- The law of the total of the first `m` claims. -/
private noncomputable def claimsLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (m : ℕ) : Measure ℝ :=
  P.map fun ω ↦ ∑ l : Fin m, X l ω

/-- The compound Poisson law with Poisson parameter `q`: the law of the total of a
Poisson-distributed number of claims. -/
private noncomputable def compoundLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (q : ℝ≥0) : Measure ℝ :=
  (poissonMeasure q).bind (claimsLaw P X)

private theorem isProbabilityMeasure_compoundLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (q : ℝ≥0) :
    IsProbabilityMeasure (compoundLaw P X q) := by
  constructor
  rw [compoundLaw, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp [claimsLaw]

private theorem lintegral_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (f : ι → Ω → ℝ≥0∞) (hm : ∀ i, AEMeasurable (f i) P)
    (hi : iIndepFun f P) : ∫⁻ ω, ∏ i, f i ω ∂P = ∏ i, ∫⁻ ω, f i ω ∂P := by
  have hie : iIndepFun (fun i ↦ (hm i).mk (f i)) P := hi.congr fun i ↦ (hm i).ae_eq_mk
  have he : (fun ω ↦ ∏ i, f i ω) =ᵐ[P] fun ω ↦ ∏ i, (hm i).mk (f i) ω := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hm i).ae_eq_mk] with ω hω
    exact Finset.prod_congr rfl fun i _ ↦ hω i
  rw [lintegral_congr_ae he, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hie
    fun i ↦ (hm i).measurable_mk]
  exact Finset.prod_congr rfl fun i _ ↦ (lintegral_congr_ae (hm i).ae_eq_mk).symm

/-- **Increments of the compound Poisson process.** Over a nondecreasing grid `t`, the
increments of `t ↦ ∑ i < N t, X i` are independent, with the compound Poisson laws of
parameters `rate (t (j + 1) - t j)`. -/
private theorem map_compound_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {X : ℕ → Ω → ℝ} {rate : ℝ≥0}
    (hN : IsPoissonProcess N rate P) (hXmeas : ∀ i, Measurable (X i))
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    P.map (fun ω (j : Fin n) ↦ ∑ i ∈ Finset.range (N (t j.succ) ω), X i ω -
        ∑ i ∈ Finset.range (N (t j.castSucc) ω), X i ω) =
      Measure.pi fun j ↦ compoundLaw P X (rate * (t j.succ - t j.castSucc)) := by
  have hmN : ∀ s, AEMeasurable (N s) P := fun s ↦ by
    refine (hN.hasLaw_sub (s := 0) (t := s) bot_le).aemeasurable.congr ?_
    filter_upwards [hN.ae_zero] with ω hω
    simp [hω]
  set Nv : Ω → (Fin (n + 1) → ℕ) := fun ω i ↦ N (t i) ω
  set Xv : Ω → (ℕ → ℝ) := fun ω i ↦ X i ω
  have hNvm : AEMeasurable Nv P := AEMeasurable.of_eval fun i ↦ hmN (t i)
  have hXvm : Measurable Xv := Measurable.of_eval hXmeas
  have hind : IndepFun Nv Xv P :=
    hNX.comp (Measurable.of_eval (f := fun (g : ℝ≥0 → ℕ) (i : Fin (n + 1)) ↦ g (t i))
      fun i ↦ measurable_pi_apply (t i)) measurable_id
  set Cm : (Fin (n + 1) → ℕ) × (ℕ → ℝ) → (Fin n → ℝ) := fun p j ↦
    ∑ i ∈ Finset.range (p.1 j.succ), p.2 i - ∑ i ∈ Finset.range (p.1 j.castSucc), p.2 i
  have hCm : Measurable Cm := by
    refine measurable_from_prod_countable_right fun c ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Cm]
    fun_prop
  have hcomp : (fun ω (j : Fin n) ↦ ∑ i ∈ Finset.range (N (t j.succ) ω), X i ω -
      ∑ i ∈ Finset.range (N (t j.castSucc) ω), X i ω) = Cm ∘ fun ω ↦ (Nv ω, Xv ω) := rfl
  have : ∀ q, IsProbabilityMeasure (compoundLaw P X q) := isProbabilityMeasure_compoundLaw P X
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hCm.aemeasurable
    (hNvm.prodMk hXvm.aemeasurable), hind.map_prod_eq_prod_map_map hNvm hXvm.aemeasurable]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hS : MeasurableSet (Cm ⁻¹' Set.univ.pi s) := hCm (MeasurableSet.univ_pi hs)
  rw [Measure.map_apply hCm (MeasurableSet.univ_pi hs), Measure.prod_apply hS]
  have hcAE : ∀ᵐ c ∂P.map Nv, Monotone c :=
    (ae_map_iff hNvm MeasurableSet.of_discrete).2 (by
      filter_upwards [hN.ae_monotone] with ω hω using hω.comp ht)
  have hcond : (∫⁻ c, (P.map Xv) (Prod.mk c ⁻¹' (Cm ⁻¹' Set.univ.pi s)) ∂P.map Nv) =
      ∫⁻ c, ∏ j, claimsLaw P X (c j.succ - c j.castSucc) (s j) ∂P.map Nv := by
    refine lintegral_congr_ae ?_
    filter_upwards [hcAE] with c hc
    rw [Measure.map_apply hXvm (hS.preimage measurable_prodMk_left)]
    have hset : Xv ⁻¹' (Prod.mk c ⁻¹' (Cm ⁻¹' Set.univ.pi s)) = {ω | ∀ j : Fin n,
        ∑ i ∈ Finset.range (c j.succ), X i ω - ∑ i ∈ Finset.range (c j.castSucc), X i ω ∈
          s j} := by
      ext ω
      simp [Cm, Xv]
    rw [hset]
    exact measure_blocks hXmeas hXind hXlaw c hc s hs
  rw [hcond, lintegral_map' Measurable.of_discrete.aemeasurable hNvm]
  have hif := (hN.hasIndepIncrements n t ht).comp (fun j (m : ℕ) ↦ claimsLaw P X m (s j))
    (fun _ ↦ Measurable.of_discrete)
  refine (lintegral_prod_of_iIndepFun _ (fun j ↦ Measurable.of_discrete.comp_aemeasurable
    (hN.hasLaw_sub (ht j.castSucc_le_succ)).aemeasurable) hif).trans ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [compoundLaw, Measure.bind_apply (hs j) Measurable.of_discrete.aemeasurable]
  exact (hN.hasLaw_sub (ht j.castSucc_le_succ)).lintegral_comp
    (f := fun m ↦ claimsLaw P X m (s j)) Measurable.of_discrete.aemeasurable

/-- The exponential moment of the compound Poisson law:
`∫ exp (r u) d(compoundLaw q) = exp (q (M(r) - 1))`. -/
private theorem lintegral_exp_compoundLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hXmeas : ∀ i, Measurable (X i))
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P) {r : ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P) (q : ℝ≥0) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (r * u)) ∂compoundLaw P X q =
      ENNReal.ofReal (Real.exp (q * (mgf (X 0) P r - 1))) := by
  set M := mgf (X 0) P r
  have hM0 : 0 ≤ M := mgf_nonneg
  have hM : ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X 0 ω)) ∂P = ENNReal.ofReal M :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)).symm
  have hinner : ∀ m : ℕ, ∫⁻ u, ENNReal.ofReal (Real.exp (r * u)) ∂claimsLaw P X m =
      ENNReal.ofReal M ^ m := by
    intro m
    rw [claimsLaw, lintegral_map (by fun_prop) (Finset.measurable_sum _ fun l _ ↦ hXmeas _)]
    have hprod : ∀ ω, ENNReal.ofReal (Real.exp (r * ∑ l : Fin m, X l ω)) =
        ∏ l : Fin m, ENNReal.ofReal (Real.exp (r * X l ω)) := by
      intro ω
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun l _ ↦ (Real.exp_pos _).le]
    simp_rw [hprod]
    have hind : iIndepFun (fun (l : Fin m) ω ↦ ENNReal.ofReal (Real.exp (r * X l ω))) P :=
      (hXind.precomp Fin.val_injective).comp (fun _ x ↦ ENNReal.ofReal (Real.exp (r * x)))
        (fun _ ↦ by fun_prop)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
      (fun l ↦ by fun_prop)]
    have hl : ∀ l : Fin m, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X l ω)) ∂P =
        ENNReal.ofReal M := by
      intro l
      rw [← hM]
      exact ((hXlaw l).comp (u := fun x ↦ ENNReal.ofReal (Real.exp (r * x)))
        (by fun_prop)).lintegral_eq
    simp [hl]
  rw [compoundLaw, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
    (by fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.exp (r * u))).aemeasurable]
  simp_rw [hinner]
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton, ← ENNReal.ofReal_pow hM0,
    ← ENNReal.ofReal_mul (pow_nonneg hM0 _)]
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((q : ℝ) * M)).mul_left (Real.exp (-q))
  have hterm : ∀ m : ℕ, M ^ m * (Real.exp (-q) * (q : ℝ) ^ m / (m.factorial : ℝ)) =
      Real.exp (-q) * (((q : ℝ) * M) ^ m / (m.factorial : ℝ)) := fun m ↦ by ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hs.summable, hs.tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 2
  ring

/-- If `A` is independent of `B` and `(A, B)` is independent of `C`, then `A` is independent of
`(B, C)`. -/
private theorem indepFun_prodMk_right {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (hAB : IndepFun A B P) (hABC : IndepFun (fun ω ↦ (A ω, B ω)) C P) :
    IndepFun A (fun ω ↦ (B ω, C ω)) P := by
  have hBC : IndepFun B C P := hABC.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable (hB.prodMk hC).aemeasurable,
    hBC.map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable]
  have h1 : P.map (fun ω ↦ (A ω, (B ω, C ω))) =
      (P.map (fun ω ↦ ((A ω, B ω), C ω))).map MeasurableEquiv.prodAssoc := by
    rw [Measure.map_map (MeasurableEquiv.measurable _) ((hA.prodMk hB).prodMk hC)]
    rfl
  rw [h1, hABC.map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hC.aemeasurable,
    hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable]
  exact (measurePreserving_prodAssoc _ _ _).map_eq

/-- Brownian increments after `s` are independent of the natural filtration of `(R, W)` at `s`,
when `W` is a Brownian motion independent of the process `R`. -/
private theorem indep_increment_natural {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ R t ω) P)
    (hRm : ∀ t, Measurable (R t)) (hWm : ∀ t, Measurable (W t))
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (R t ω, W t ω))) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
      (Filtration.natural (fun t ω ↦ (R t ω, W t ω)) hPair s) P := by
  set A : Ω → ℝ := fun ω ↦ W t ω - W s ω
  set B : Ω → (Set.Iic s → ℝ) := fun ω j ↦ W j ω
  set C : Ω → (Set.Iic s → ℝ) := fun ω j ↦ R j ω
  have hAm : Measurable A := (hWm t).sub (hWm s)
  have hBm : Measurable B := Measurable.of_eval fun j ↦ hWm j
  have hCm : Measurable C := Measurable.of_eval fun j ↦ hRm j
  have hAB : IndepFun A B P := by
    have h := (hW.toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_apply (t - s)) measurable_id
    have heq : (fun ω ↦ W (s + (t - s)) ω - W s ω) = A := by
      rw [add_tsub_cancel_of_le hst]
    rw [← heq]
    exact h
  have hABC : IndepFun (fun ω ↦ (A ω, B ω)) C P := by
    have hψ : Measurable fun f : ℝ≥0 → ℝ ↦ (f t - f s, fun j : Set.Iic s ↦ f j) := by
      fun_prop
    have hχ : Measurable fun f : ℝ≥0 → ℝ ↦ fun j : Set.Iic s ↦ f j := by fun_prop
    exact hWR.comp hψ hχ
  have hind := indepFun_prodMk_right hAm hBm hCm hAB hABC
  rw [IndepFun_iff_Indep] at hind
  refine indep_of_indep_of_le_right hind ?_
  rw [Filtration.natural_eq_comap]
  have hφ : Measurable fun p : (Set.Iic s → ℝ) × (Set.Iic s → ℝ) ↦
      fun j : Set.Iic s ↦ (p.2 j, p.1 j) := by fun_prop
  have hcomp : (fun ω (j : Set.Iic s) ↦ (R j ω, W j ω)) =
      (fun p : (Set.Iic s → ℝ) × (Set.Iic s → ℝ) ↦ fun j : Set.Iic s ↦ (p.2 j, p.1 j)) ∘
        fun ω ↦ (B ω, C ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

/-- The Brownian motion is adapted to the natural filtration of `(R, W)`. -/
private theorem adapted_natural_snd {Ω : Type*} [MeasurableSpace Ω] {R W : ℝ≥0 → Ω → ℝ}
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (R t ω, W t ω))) :
    Adapted (Filtration.natural (fun t ω ↦ (R t ω, W t ω)) hPair) W := fun t ↦
  measurable_snd.comp ((Filtration.stronglyAdapted_natural hPair) t).measurable

/-- For a constant strategy `k`, the local Brownian integral has continuous paths and equals
`k (W t - W 0)` almost surely at every time. -/
private theorem localBrownianIntegral_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hBF : Adapted F W)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
      (F s) P) (k : ℝ) :
    (∀ ω, Continuous fun t ↦ localBrownianIntegral P F W (fun _ _ ↦ k) t ω) ∧
      ∀ t, localBrownianIntegral P F W (fun _ _ ↦ k) t =ᵐ[P] fun ω ↦ k * (W t ω - W 0 ω) := by
  classical
  have hI : ∀ t, itoIntegral P F W (fun _ _ ↦ k) t =ᵐ[P] fun ω ↦ k * (W t ω - W 0 ω) := by
    intro t
    filter_upwards [itoIntegral_deterministic_eq hW hBF hInd (g := fun _ ↦ k) contDiff_const t]
      with ω hω
    rw [hω]
    simp only [deriv_const, zero_mul, intervalIntegral.integral_zero, sub_zero]
    ring
  have htrunc : ∀ n : ℕ, |k| ≤ n →
      (fun (s : ℝ≥0) (ω : Ω) ↦ max (-(n : ℝ)) (min ((fun _ _ ↦ k : ℝ≥0 → Ω → ℝ) s ω) n)) =
        fun _ _ ↦ k := by
    intro n hn
    funext s ω
    rw [min_eq_left ((le_abs_self k).trans hn),
      max_eq_right (neg_le.1 ((neg_le_abs k).trans hn))]
  set J : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if Continuous (fun u ↦ W u ω) then k * (W t ω - W 0 ω) else 0
  have hJcont : ∀ ω, Continuous fun t ↦ J t ω := by
    intro ω
    by_cases h : Continuous (fun u ↦ W u ω)
    · simp only [J, h, ite_true]
      exact continuous_const.mul (h.sub continuous_const)
    · simp only [J, h, ite_false]
      exact continuous_const
  have hJ : ∀ t, J t =ᵐ[P] fun ω ↦ k * (W t ω - W 0 ω) := by
    intro t
    filter_upwards [hW.cont] with ω hω
    simp [J, hω]
  have hconv : ∀ t, TendstoInMeasure P (fun n : ℕ ↦ itoIntegral P F W
      (fun s ω ↦ max (-(n : ℝ)) (min ((fun _ _ ↦ k : ℝ≥0 → Ω → ℝ) s ω) (n : ℝ))) t)
        atTop (J t) := by
    intro t
    have h0 : TendstoInMeasure P (fun _ : ℕ ↦ J t) atTop (J t) := by
      intro ε hε
      simp [not_le.2 hε]
    refine h0.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop ⌈|k|⌉₊] with n hn
    rw [htrunc n (Nat.ceil_le.1 hn)]
    exact (hJ t).trans (hI t).symm
  have hex : ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ J t ω) ∧
      ∀ t, TendstoInMeasure P (fun n : ℕ ↦ itoIntegral P F W
        (fun s ω ↦ max (-(n : ℝ)) (min ((fun _ _ ↦ k : ℝ≥0 → Ω → ℝ) s ω) (n : ℝ))) t)
          atTop (J t) := ⟨J, hJcont, hconv⟩
  have hL : localBrownianIntegral P F W (fun _ _ ↦ k) = hex.choose := by
    unfold localBrownianIntegral
    exact dite_eq_left hex
  rw [hL]
  exact ⟨hex.choose_spec.1, fun t ↦
    (tendstoInMeasure_ae_unique (hex.choose_spec.2 t) (hconv t)).trans (hJ t)⟩

private theorem sum_ite_telescope (F : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    ∑ j : Fin n, (if (j : ℕ) < i then F (j + 1) - F j else 0) = F i - F 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < i then F (j + 1) - F j else 0) n,
    ← Finset.sum_filter]
  have hfilter : (Finset.range n).filter (· < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.sum_range_sub]

private theorem lintegral_exp_gaussianReal (v : ℝ≥0) (s : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂gaussianReal 0 v =
      ENNReal.ofReal (Real.exp (v * s ^ 2 / 2)) := by
  have hmgf : mgf id (gaussianReal 0 v) s = Real.exp (v * s ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s)
    (ae_of_all _ fun y ↦ (Real.exp_pos _).le), ← hmgf]
  rfl

/-- **Lundberg bound on a grid.** For `Y t = x + d t - ∑ i < N t, X i + σ (W t - W 0)` with
`rate (M(r) - 1) - r d + r² σ² / 2 = 0`, the probability that `Y` is negative at one of the
grid times `i δ`, `i ≤ n`, is at most `exp (-r x)`. -/
private theorem grid_ruin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {rate : ℝ≥0} {c : ℝ} (hN : IsPoissonProcess N rate P) (hXmeas : ∀ i, Measurable (X i))
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P) (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X c 0 t ω) P)
    (hRm : ∀ t, Measurable (reserve N X c 0 t)) (hWm : ∀ t, Measurable (W t))
    {r d σ : ℝ} (hr : 0 < r) (hint : Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P)
    (hbal : (rate : ℝ) * (mgf (X 0) P r - 1) - r * d + r ^ 2 * σ ^ 2 / 2 = 0)
    (x : ℝ) (n : ℕ) (δ : ℝ≥0) :
    P {ω | ∃ i ≤ n, x + d * ((i : ℝ≥0) * δ : ℝ≥0) -
        ∑ l ∈ Finset.range (N ((i : ℝ≥0) * δ) ω), X l ω +
          σ * (W ((i : ℝ≥0) * δ) ω - W 0 ω) < 0} ≤
      ENNReal.ofReal (Real.exp (-r * x)) := by
  set τ : ℕ → ℝ≥0 := fun l ↦ (l : ℝ≥0) * δ with hτ
  set t : Fin (n + 1) → ℝ≥0 := fun i ↦ τ i
  have ht : Monotone t := fun i j hij ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Fin.le_iff_val_le_val.1 hij)) zero_le
  set S : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ l ∈ Finset.range (N s ω), X l ω
  set U : Fin n → Ω → ℝ := fun j ω ↦ S (t j.succ) ω - S (t j.castSucc) ω
  set V : Fin n → Ω → ℝ := fun j ω ↦ W (t j.succ) ω - W (t j.castSucc) ω
  have htsucc : ∀ j : Fin n, t j.succ = τ (j + 1) := fun j ↦ by simp [t]
  have htcast : ∀ j : Fin n, t j.castSucc = τ j := fun j ↦ by simp [t]
  have hdt : ∀ j : Fin n, t j.succ - t j.castSucc = δ := fun j ↦ by
    rw [htsucc, htcast, hτ]
    push_cast
    rw [add_mul, one_mul, add_tsub_cancel_left]
  have hSm : ∀ s, Measurable (S s) := by
    intro s
    have hSeq : S s = fun ω ↦ c * s - reserve N X c 0 s ω := by
      funext ω
      simp [S, reserve]
    rw [hSeq]
    exact measurable_const.sub (hRm s)
  have hUm : ∀ j, Measurable (U j) := fun j ↦ (hSm _).sub (hSm _)
  have hVm : ∀ j, Measurable (V j) := fun j ↦ (hWm _).sub (hWm _)
  have : IsProbabilityMeasure (compoundLaw P X (rate * δ)) :=
    isProbabilityMeasure_compoundLaw P X _
  set ρ := compoundLaw P X (rate * δ)
  set γ := gaussianReal 0 δ
  have hlawU : P.map (fun ω j ↦ U j ω) = Measure.pi (fun _ : Fin n ↦ ρ) := by
    rw [map_compound_increments hN hXmeas hXind hXlaw hNX t ht]
    simp_rw [hdt]
    rfl
  have hlawV : P.map (fun ω j ↦ V j ω) = Measure.pi (fun _ : Fin n ↦ γ) := by
    rw [(hW.toIsPreBrownianReal.hasIndepIncrements n t ht).map_fun_eq_pi_map
      (fun j ↦ (hVm j).aemeasurable)]
    congr 1
    funext j
    have hlaw := (hW.toIsPreBrownianReal.hasLaw_sub (t j.succ) (t j.castSucc)).map_eq
    have hnd : nndist (t j.succ).1 (t j.castSucc).1 = δ := by
      have h1 : ((t j.succ).1 : ℝ) = ((j : ℝ) + 1) * δ := by simp [t, τ]
      have h2 : ((t j.castSucc).1 : ℝ) = (j : ℝ) * δ := by simp [t, τ]
      ext
      rw [coe_nndist, Real.dist_eq, h1, h2, show ((j : ℝ) + 1) * δ - j * δ = δ by ring,
        abs_of_nonneg δ.coe_nonneg]
    rw [hnd] at hlaw
    exact hlaw
  have hUV : IndepFun (fun ω j ↦ U j ω) (fun ω j ↦ V j ω) P := by
    have hφ : Measurable fun f : ℝ≥0 → ℝ ↦ fun j : Fin n ↦
        (c * t j.succ - f (t j.succ)) - (c * t j.castSucc - f (t j.castSucc)) := by fun_prop
    have hψ : Measurable fun f : ℝ≥0 → ℝ ↦ fun j : Fin n ↦ f (t j.succ) - f (t j.castSucc) := by
      fun_prop
    have h := (hWR.comp hψ hφ).symm
    have hfun : (fun ω j ↦ U j ω) = (fun f : ℝ≥0 → ℝ ↦ fun j : Fin n ↦
        (c * t j.succ - f (t j.succ)) - (c * t j.castSucc - f (t j.castSucc))) ∘
          fun ω t ↦ reserve N X c 0 t ω := by
      funext ω j
      simp only [Function.comp_apply, U, S, reserve]
      ring
    rw [hfun]
    exact h
  have hpair : P.map (fun ω j ↦ (U j ω, V j ω)) = Measure.pi (fun _ : Fin n ↦ ρ.prod γ) := by
    have hcomp : (fun ω j ↦ (U j ω, V j ω)) =
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm ∘
          fun ω ↦ ((fun j ↦ U j ω), (fun j ↦ V j ω)) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _)
      ((Measurable.of_eval hUm).prodMk (Measurable.of_eval hVm)),
      hUV.map_prod_eq_prod_map_map (Measurable.of_eval hUm).aemeasurable
        (Measurable.of_eval hVm).aemeasurable, hlawU, hlawV]
    exact (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ ↦ ρ) (fun _ ↦ γ))).map_eq
  set g : ℝ × ℝ → ℝ := fun p ↦ d * δ - p.1 + σ * p.2
  have hg : Measurable g := by fun_prop
  have hstep : ∫⁻ p, ENNReal.ofReal (Real.exp (-r * g p)) ∂ρ.prod γ ≤ 1 := by
    have hsplit : ∀ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-r * g p)) =
        ENNReal.ofReal (Real.exp (-r * d * δ)) * (ENNReal.ofReal (Real.exp (r * p.1)) *
          ENNReal.ofReal (Real.exp (-r * σ * p.2))) := by
      intro p
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      simp only [g]
      ring
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_prod_mul (f := fun u ↦ ENNReal.ofReal (Real.exp (r * u)))
        (g := fun v ↦ ENNReal.ofReal (Real.exp (-r * σ * v))) (by fun_prop) (by fun_prop),
      lintegral_exp_compoundLaw hXmeas hXind hXlaw hint, lintegral_exp_gaussianReal,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    have hzero : -r * d * δ + (((rate * δ : ℝ≥0) : ℝ) * (mgf (X 0) P r - 1) +
        (δ : ℝ) * (-r * σ) ^ 2 / 2) = 0 := by
      push_cast
      linear_combination (δ : ℝ) * hbal
    rw [hzero, Real.exp_zero, ENNReal.ofReal_one]
  have hdisc := pi_ruin_le hr hg n (fun _ ↦ ρ.prod γ) (fun _ ↦ hstep) x
  rw [← hpair] at hdisc
  refine le_trans ?_ ((Measure.le_map_apply
    (Measurable.of_eval fun j ↦ (hUm j).prodMk (hVm j)).aemeasurable _).trans hdisc)
  refine measure_mono_ae ?_
  filter_upwards [hN.ae_zero] with ω h0 hω
  obtain ⟨i, hi, hneg⟩ := hω
  refine ⟨i, hi, ?_⟩
  set G : ℕ → ℝ := fun l ↦ d * (τ l : ℝ) - S (τ l) ω + σ * W (τ l) ω
  have hgj : ∀ j : Fin n, g (U j ω, V j ω) = G (j + 1) - G j := by
    intro j
    simp only [g, U, V, G, htsucc, htcast, hτ]
    push_cast
    ring
  simp only [hgj]
  rw [sum_ite_telescope G hi]
  have hG0 : G 0 = σ * W 0 ω := by
    simp [G, τ, S, h0]
  rw [hG0]
  simp only [G, τ, S] at hneg ⊢
  linarith

/-- A function that is negative on a right neighbourhood of `t` is negative at some dyadic time
`i / 2 ^ m` with `i ≤ m 2 ^ m`. -/
private theorem exists_dyadic_lt_zero {Y : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hY : ∀ᶠ s in 𝓝[≥] t, Y s < 0) :
    ∃ m : ℕ, ∃ i ≤ m * 2 ^ m, Y ((i : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹) < 0 := by
  set s : ℕ → ℝ≥0 := fun m ↦ (⌈t * 2 ^ m⌉₊ : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ with hs
  have h2 : ∀ m : ℕ, (0 : ℝ≥0) < 2 ^ m := fun m ↦ pow_pos two_pos m
  have hs_ge : ∀ m, t ≤ s m := fun m ↦ by
    rw [hs, le_mul_inv_iff₀ (h2 m)]
    exact Nat.le_ceil _
  have hs_le : ∀ m, s m ≤ t + ((2 : ℝ≥0) ^ m)⁻¹ := fun m ↦ by
    rw [hs, mul_inv_le_iff₀ (h2 m), add_mul, inv_mul_cancel₀ (h2 m).ne']
    exact (Nat.ceil_lt_add_one zero_le).le
  have hupper : Tendsto (fun m : ℕ ↦ t + ((2 : ℝ≥0) ^ m)⁻¹) atTop (𝓝 t) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0) ^ m)⁻¹) atTop (𝓝 0) := by
      simp_rw [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by norm_num)
    simpa using tendsto_const_nhds.add h0
  have hlim : Tendsto s atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hupper hs_ge hs_le, Eventually.of_forall hs_ge⟩
  have hev : ∀ᶠ m : ℕ in atTop, ⌈t * 2 ^ m⌉₊ ≤ m * 2 ^ m := by
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with m hm
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right ((Nat.le_ceil t).trans (Nat.cast_le.2 hm)) zero_le
  obtain ⟨m, h1, h2'⟩ := ((hlim.eventually hY).and hev).exists
  exact ⟨m, ⌈t * 2 ^ m⌉₊, h2', h1⟩

/-- **Lundberg bound for the optimal ruin probability.** If `rate (M(r) - 1) = c r + a² / (2 b²)`
with `r > 0` and `exp (r X 0)` integrable, then the optimal ruin probability is at most
`exp (-r x)` for every real `x`: investing the constant amount `a / (b² r)` in the stock already
achieves this bound. -/
private theorem optimalRuinProbability_le_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (rate : ℝ≥0) (c a b : ℝ) (hb : b ≠ 0) (hN : IsPoissonProcess N rate P)
    (hNright : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    (hXmeas : ∀ i, Measurable (X i)) (hXind : iIndepFun X P)
    (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P) (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X c 0 t ω) P)
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (reserve N X c 0 t ω, W t ω)))
    {r : ℝ} (hr : 0 < r) (hint : Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P)
    (heq : (rate : ℝ) * (mgf (X 0) P r - 1) = c * r + a ^ 2 / (2 * b ^ 2)) (x : ℝ) :
    optimalRuinProbability P (Filtration.natural (fun t ω ↦ (reserve N X c 0 t ω, W t ω)) hPair)
      N X W c a b x ≤ ENNReal.ofReal (Real.exp (-r * x)) := by
  set F := Filtration.natural (fun t ω ↦ (reserve N X c 0 t ω, W t ω)) hPair
  have hRm : ∀ t, Measurable (reserve N X c 0 t) := fun t ↦ (hPair t).measurable.fst
  have hWm : ∀ t, Measurable (W t) := fun t ↦ (hPair t).measurable.snd
  have hBF : Adapted F W := adapted_natural_snd hPair
  have hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P :=
    indep_increment_natural hW hWR hRm hWm hPair
  set k : ℝ := a / (b ^ 2 * r) with hk
  have hK : Admissible P F (fun _ _ ↦ k) := by
    refine ⟨stronglyMeasurable_const, fun t ↦ ae_of_all _ fun ω ↦ ?_⟩
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine (iInf_le (fun K' : {K : ℝ≥0 → Ω → ℝ // Admissible P F K} ↦
    ruinProbability P F N X W K'.1 c a b x) ⟨fun _ _ ↦ k, hK⟩).trans ?_
  obtain ⟨hLcont, hLae⟩ := localBrownianIntegral_const hW hBF hInd k
  have hY : ∀ t ω, investedReserve P F N X W (fun _ _ ↦ k) c a b x t ω =
      x + c * t - ∑ l ∈ Finset.range (N t ω), X l ω + a * (t * k) +
        b * localBrownianIntegral P F W (fun _ _ ↦ k) t ω := by
    intro t ω
    simp only [investedReserve, reserve, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  set E : ℕ → Set Ω := fun m ↦ {ω | ∃ i ≤ m * 2 ^ m,
    investedReserve P F N X W (fun _ _ ↦ k) c a b x ((i : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹) ω < 0}
  have hEmono : Monotone E := by
    refine monotone_nat_of_le_succ fun m ω hω ↦ ?_
    obtain ⟨i, hi, hneg⟩ := hω
    refine ⟨2 * i, ?_, ?_⟩
    · calc 2 * i ≤ 2 * (m * 2 ^ m) := Nat.mul_le_mul_left 2 hi
        _ ≤ (m + 1) * 2 ^ (m + 1) := by
          rw [pow_succ]
          nlinarith [Nat.zero_le (2 ^ m)]
    · have htime : ((2 * i : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (m + 1))⁻¹ =
          (i : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ := by
        ext
        push_cast
        field_simp
        ring
      rw [htime]
      exact hneg
  have hsub : {ω | ∃ t : ℝ≥0, investedReserve P F N X W (fun _ _ ↦ k) c a b x t ω < 0}
      ≤ᵐ[P] ⋃ m, E m := by
    filter_upwards [hNright] with ω hω hruin
    obtain ⟨t, ht⟩ := hruin
    have hN_ev : ∀ᶠ s in 𝓝[≥] t, N s ω = N t ω := by
      have h := hω t
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at h
      exact h
    have hLc := hLcont ω
    set φ : ℝ≥0 → ℝ := fun s ↦ x + c * s - ∑ l ∈ Finset.range (N t ω), X l ω + a * (s * k) +
      b * localBrownianIntegral P F W (fun _ _ ↦ k) s ω with hφ
    have hφc : Continuous φ := by
      simp only [hφ]
      fun_prop
    have hφt : φ t < 0 := by
      rw [hY] at ht
      exact ht
    have hφ_ev : ∀ᶠ s in 𝓝[≥] t, φ s < 0 :=
      (hφc.continuousAt.eventually_lt continuousAt_const hφt).filter_mono nhdsWithin_le_nhds
    have hY_ev : ∀ᶠ s in 𝓝[≥] t,
        investedReserve P F N X W (fun _ _ ↦ k) c a b x s ω < 0 := by
      filter_upwards [hN_ev, hφ_ev] with s hs1 hs2
      rw [hY, hs1]
      exact hs2
    obtain ⟨m, i, hi, hneg⟩ := exists_dyadic_lt_zero hY_ev
    exact Set.mem_iUnion.2 ⟨m, i, hi, hneg⟩
  have hbal : (rate : ℝ) * (mgf (X 0) P r - 1) - r * (c + a * k) +
      r ^ 2 * (b * k) ^ 2 / 2 = 0 := by
    rw [heq, hk]
    field_simp
    ring
  have hbound : ∀ m, P (E m) ≤ ENNReal.ofReal (Real.exp (-r * x)) := by
    intro m
    refine le_trans (measure_mono_ae ?_) (grid_ruin_le hN hXmeas hXind hXlaw hNX hW hWR hRm hWm
      hr hint hbal x (m * 2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹)
    have hLall : ∀ᵐ ω ∂P, ∀ i : ℕ,
        localBrownianIntegral P F W (fun _ _ ↦ k) ((i : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹) ω =
          k * (W ((i : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹) ω - W 0 ω) :=
      ae_all_iff.2 fun i ↦ hLae _
    filter_upwards [hLall] with ω hω hEω
    obtain ⟨i, hi, hneg⟩ := hEω
    refine ⟨i, hi, ?_⟩
    rw [hY, hω i] at hneg
    linear_combination hneg
  calc ruinProbability P F N X W (fun _ _ ↦ k) c a b x
      = P {ω | ∃ t : ℝ≥0, investedReserve P F N X W (fun _ _ ↦ k) c a b x t ω < 0} := rfl
    _ ≤ P (⋃ m, E m) := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (Real.exp (-r * x)) :=
      le_of_tendsto' (tendsto_measure_iUnion_atTop hEmono) hbound

/-- **Lundberg bound for ruin with investment in a stock, general form.**
On a probability space, let `N` be a Poisson process of intensity `λ > 0` with
almost surely right-continuous paths. Let the measurable claims `X i` be independent,
identically distributed, and positive almost surely, and independent of `N`.
For `c ∈ ℝ`, let `R(t, x) = x + c * t - ∑ i < N(t), X i` be the reserve.
Let `W` be a standard Brownian motion independent of `R(·, 0)`, and suppose
`(R(t, 0), W(t))` is strongly measurable for each time. Let `a, b ∈ ℝ \ {0}`.
For `h(r) = E[exp(r X 0)] - 1`, assume the exponential is
integrable for every real `r < rInfinity`, where `rInfinity ∈ (0, ∞]`, and
`h(r) → ∞` as `r ↑ rInfinity`.

The equation `λ * h(r) = c * r + a² / (2 * b²)` has a unique solution
`rHat ∈ (0, rInfinity)`. For every real `x`, the infimum of the ruin probabilities
over admissible strategies satisfies `Ψ*(x) ≤ exp(-rHat * x)`. Every `ν > 0` with
integrable `exp(ν * X 0)` satisfying `λ * h(ν) = c * ν` satisfies `ν < rHat`.

Times are nonnegative reals and probabilities take values in `ℝ≥0∞`.
The filtration is the natural filtration generated by `(R(t, 0), W(t))`.
Admissible strategies are strongly predictable for this filtration and have
almost surely finite local square integral at every horizon.
The Brownian integral is `localBrownianIntegral`: a chosen continuous version of
the limits in probability of bounded-truncation Itô integrals, or zero when no
such version exists. The wealth under a strategy `K` is
`R(t, x) + a * ∫₀ᵗ K(s) ds + b * ∫₀ᵗ K(s) dW(s)`, and ruin means strictly negative
wealth at some nonnegative real time. Claim `X 0` is the first claim.

The source states the bound for `x ≥ 0`, and the comparison with `ν` under `E[X 0] < c / λ`.
The bound for `x < 0`, and the comparison without that condition and without integrability of
`X 0`, are derived here.

Source: [J. Gaier, P. Grandits and W. Schachermayer, *Asymptotic ruin probabilities and optimal
investment* (Section 2, (2)–(9); Section 3, (10), Theorem 1 and Lemma 2)][gaier2002asymptotic]. -/
public theorem lundberg_stock_investment'
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (rate : ℝ≥0) (c a b : ℝ) (rInfinity : EReal)
    (hRate : 0 < rate) (ha : a ≠ 0) (hb : b ≠ 0)
    (hN : IsPoissonProcess N rate P)
    (hNright : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    (hXmeas : ∀ i, Measurable (X i))
    (hXpos : ∀ᵐ ω ∂P, 0 < X 0 ω)
    (hXind : iIndepFun X P)
    (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P)
    (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X c 0 t ω) P)
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (reserve N X c 0 t ω, W t ω)))
    (hEndpoint : (0 : EReal) < rInfinity)
    (hExp : ∀ r : ℝ, (r : EReal) < rInfinity →
      Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P)
    (hBlowup : Tendsto (fun r : ℝ ↦ mgf (X 0) P r - 1)
      (Filter.comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] rInfinity)) atTop) :
    let F := Filtration.natural (fun t ω ↦ (reserve N X c 0 t ω, W t ω)) hPair
    let h := fun r : ℝ ↦ mgf (X 0) P r - 1
    ∃ rHat : ℝ,
      (0 < rHat ∧ (rHat : EReal) < rInfinity ∧
        (rate : ℝ) * h rHat = c * rHat + a ^ 2 / (2 * b ^ 2)) ∧
      (∀ r : ℝ, 0 < r → (r : EReal) < rInfinity →
        (rate : ℝ) * h r = c * r + a ^ 2 / (2 * b ^ 2) → r = rHat) ∧
      (∀ x : ℝ, optimalRuinProbability P F N X W c a b x ≤
        ENNReal.ofReal (Real.exp (-rHat * x))) ∧
      (∀ ν : ℝ, 0 < ν → Integrable (fun ω ↦ Real.exp (ν * X 0 ω)) P →
        (rate : ℝ) * h ν = c * ν → ν < rHat) := by
  intro F h
  have hC : 0 < a ^ 2 / (2 * b ^ 2) := by positivity
  obtain ⟨rHat, ⟨hpos, hlt, heq⟩, huniq, hnu⟩ :=
    exists_unique_root_gap P (X 0) rate c (a ^ 2 / (2 * b ^ 2)) rInfinity (hXmeas 0)
      (by exact_mod_cast hRate) hC hXpos hEndpoint hExp hBlowup
  exact ⟨rHat, ⟨hpos, hlt, heq⟩, huniq, optimalRuinProbability_le_exp P N X W rate c a b hb hN
    hNright hXmeas hXind hXlaw hNX hW hWR hPair hpos (hExp rHat hlt) heq, hnu⟩

/-- **Lundberg bound for ruin with investment in a stock.**
On a probability space, let `N` be a Poisson process of intensity `λ > 0` with
almost surely right-continuous paths. Let the measurable claims `X i` be independent,
identically distributed, and positive almost surely, and independent of `N`.
Let `W` be a standard Brownian motion independent of `R(·, 0)`, and suppose
`(R(t, 0), W(t))` is strongly measurable for each time. Let `c ∈ ℝ` and
`a, b ∈ ℝ \ {0}`. For `h(r) = E[exp(r X 0)] - 1`, assume the exponential is
integrable for every real `r < rInfinity`, where `rInfinity ∈ (0, ∞]`, and
`h(r) → ∞` as `r ↑ rInfinity`.

The equation `λ * h(r) = c * r + a² / (2 * b²)` has a unique solution
`rHat ∈ (0, rInfinity)`. For every `x ≥ 0`, the infimum of the ruin probabilities
over admissible strategies satisfies `Ψ*(x) ≤ exp(-rHat * x)`.
If `X 0` is integrable and `E[X 0] < c / λ`, then every `ν > 0` with
integrable `exp(ν * X 0)` satisfying `λ * h(ν) = c * ν` satisfies `ν < rHat`.

Times are nonnegative reals and probabilities take values in `ℝ≥0∞`.
The filtration is the natural filtration generated by `(R(t, 0), W(t))`.
Admissible strategies are strongly predictable for this filtration and have
almost surely finite local square integral at every horizon.
The Brownian integral is `localBrownianIntegral`: a chosen continuous version of
the limits in probability of bounded-truncation Itô integrals, or zero when no
such version exists. The stock gain is `a * ∫₀ᵗ K(s) ds + b * ∫₀ᵗ K(s) dW(s)`,
and ruin means strictly negative wealth at some nonnegative real time.
Claim `X 0` is the first claim.

Source: J. Gaier, P. Grandits and W. Schachermayer, “Asymptotic ruin probabilities and optimal
investment”, Annals of Applied Probability 13(3):1054–1076 (2003),
https://doi.org/10.1214/aoap/1060202834, Section 2, (2)–(9); Section 3, (10),
Theorem 1 and Lemma 2. -/
public theorem lundberg_stock_investment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (rate : ℝ≥0) (c a b : ℝ) (rInfinity : EReal)
    (hRate : 0 < rate) (ha : a ≠ 0) (hb : b ≠ 0)
    (hN : IsPoissonProcess N rate P)
    (hNright : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    (hXmeas : ∀ i, Measurable (X i))
    (hXpos : ∀ᵐ ω ∂P, 0 < X 0 ω)
    (hXind : iIndepFun X P)
    (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P)
    (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X c 0 t ω) P)
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (reserve N X c 0 t ω, W t ω)))
    (hEndpoint : (0 : EReal) < rInfinity)
    (hExp : ∀ r : ℝ, (r : EReal) < rInfinity →
      Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P)
    (hBlowup : Tendsto (fun r : ℝ ↦ mgf (X 0) P r - 1)
      (Filter.comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] rInfinity)) atTop) :
    let F := Filtration.natural (fun t ω ↦ (reserve N X c 0 t ω, W t ω)) hPair
    let h := fun r : ℝ ↦ mgf (X 0) P r - 1
    ∃ rHat : ℝ,
      (0 < rHat ∧ (rHat : EReal) < rInfinity ∧
        (rate : ℝ) * h rHat = c * rHat + a ^ 2 / (2 * b ^ 2)) ∧
      (∀ r : ℝ, 0 < r → (r : EReal) < rInfinity →
        (rate : ℝ) * h r = c * r + a ^ 2 / (2 * b ^ 2) → r = rHat) ∧
      (∀ x : ℝ, 0 ≤ x → optimalRuinProbability P F N X W c a b x ≤
        ENNReal.ofReal (Real.exp (-rHat * x))) ∧
      (Integrable (X 0) P → (∫ ω, X 0 ω ∂P) < c / (rate : ℝ) →
        ∀ ν : ℝ, 0 < ν → Integrable (fun ω ↦ Real.exp (ν * X 0 ω)) P →
          (rate : ℝ) * h ν = c * ν → ν < rHat) := by
  intro F h
  obtain ⟨rHat, h₁, h₂, h₃, h₄⟩ := lundberg_stock_investment' P N X W rate c a b rInfinity
    hRate ha hb hN hNright hXmeas hXpos hXind hXlaw hNX hW hWR hPair hEndpoint hExp hBlowup
  exact ⟨rHat, h₁, h₂, fun x _ ↦ h₃ x, fun _ _ ↦ h₄⟩

end WantedExt.Economics.LundbergStockInvestmentWanted
