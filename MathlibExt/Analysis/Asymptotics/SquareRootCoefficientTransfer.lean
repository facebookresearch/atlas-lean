/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.PowerSeries.Binomial
public import MathlibExt.Analysis.Asymptotics.BenderProductCoefficient
public import MathlibExt.Analysis.Asymptotics.CatalanAsymptoticExpansion
public import MathlibExt.Analysis.Complex.HolomorphicRoot

/-!
# Square-root coefficient transfer

This file supplies the elementary singular factor used in square-root singularity analysis.  For
`ρ > 0`, `sqrtOneSubSeries ρ` is the formal branch of `√(1 - X / ρ)` with constant coefficient
`1`.  Its coefficients have the classical `n⁻³ᐟ² ρ⁻ⁿ` asymptotic, and Bender's product lemma then
transfers that asymptotic through a factor analytic on a larger disk.
-/

open Filter
open scoped ENNReal Topology

namespace MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer

@[expose] public section

/-- The formal square root of a real polynomial with constant coefficient `1`, normalized to
have constant coefficient `1`. -/
noncomputable def polynomialSqrtSeries (p : Polynomial ℝ) : PowerSeries ℝ :=
  (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst ((p : PowerSeries ℝ) - 1)

/-- The canonical polynomial square root squares to the polynomial. -/
theorem polynomialSqrtSeries_sq (p : Polynomial ℝ) (hp0 : p.eval 0 = 1) :
    polynomialSqrtSeries p ^ 2 = (p : PowerSeries ℝ) := by
  let u : PowerSeries ℝ := (p : PowerSeries ℝ) - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp [u, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp0]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hB : (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)) ^ 2 =
      1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num
    simpa using (PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  change (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst u ^ 2 = _
  rw [← PowerSeries.subst_pow hu, hB]
  simp [PowerSeries.subst_add hu, PowerSeries.subst_X hu, u]

/-- The canonical polynomial square root has constant coefficient `1`. -/
theorem polynomialSqrtSeries_constantCoeff (p : Polynomial ℝ) (hp0 : p.eval 0 = 1) :
    PowerSeries.constantCoeff (polynomialSqrtSeries p) = 1 := by
  let u : PowerSeries ℝ := (p : PowerSeries ℝ) - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp [u, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp0]
  simp only [polynomialSqrtSeries, u]
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu0]
  simp

private theorem formalMultilinearSeries_eq_ofScalars_coeff
    (q : FormalMultilinearSeries ℂ ℂ ℂ) :
    q = FormalMultilinearSeries.ofScalars ℂ (fun n => q.coeff n) := by
  ext n y
  simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]

private theorem iteratedDeriv_div_factorial_sq
    {s G : ℂ → ℂ} (hs : AnalyticAt ℂ s 0)
    (hsq : ∀ᶠ z in 𝓝 (0 : ℂ), s z ^ 2 = G z) :
    (PowerSeries.mk fun n => iteratedDeriv n s 0 / (n.factorial : ℂ)) ^ 2 =
      PowerSeries.mk fun n => iteratedDeriv n G 0 / (n.factorial : ℂ) := by
  ext n
  rw [PowerSeries.coeff_pow, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hmul := iteratedDeriv_mul (n := n) hs.contDiffAt hs.contDiffAt
  have heq : iteratedDeriv n (s * s) 0 = iteratedDeriv n G 0 := by
    apply hsq.mono (fun z hz => ?_) |>.iteratedDeriv_eq
    simpa [Pi.mul_apply, pow_two] using hz
  rw [heq] at hmul
  rw [← hmul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range_succ_iff.mp hi)
  rw [Nat.cast_choose ℂ hin]
  have hfi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hfni : ((n - i).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (n - i).factorial_ne_zero
  field_simp
  ring

/-- If a real polynomial has constant coefficient `1` and no complex zero in a disk of radius `R`,
then its canonical formal square root has radius strictly larger than every nonnegative `ρ < R`. -/
theorem polynomialSqrtSeries_radius_gt_of_zero_free
    (p : Polynomial ℝ) (ρ R : ℝ) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hp0 : p.eval 0 = 1)
    (hzero : ∀ z : ℂ, ‖z‖ < R → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ENNReal.ofReal ρ <
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n => PowerSeries.coeff n (polynomialSqrtSeries p))).radius := by
  let q : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  let U : Set ℂ := Metric.ball 0 R
  have hR : 0 < R := hρR.trans_le' hρ
  have hUo : IsOpen U := Metric.isOpen_ball
  have hUc : IsSimplyConnected U := Metric.contractibleSpace_ball.isSimplyConnected
  have hqdiff : DifferentiableOn ℂ (fun z => q.eval z) U := q.differentiable.differentiableOn
  have hqzero : ∀ z ∈ U, q.eval z ≠ 0 := by
    intro z hz
    exact hzero z (by simpa [U, q] using hz)
  obtain ⟨s, hsdiff, hsq⟩ :=
    MathlibExt.Analysis.Complex.HolomorphicRoot.exists_holomorphic_sqrt
      hUo hUc hqdiff hqzero
  have hzeroU : (0 : ℂ) ∈ U := by simp [U, hR]
  have hs0sq : s 0 ^ 2 = 1 := by simpa [q, hp0] using hsq 0 hzeroU
  let t : ℂ → ℂ := fun z => s 0 * s z
  have htdiff : DifferentiableOn ℂ t U :=
    differentiableOn_const.mul hsdiff
  have ht0 : t 0 = 1 := by simpa [t, pow_two] using hs0sq
  have htsq : ∀ z ∈ U, t z ^ 2 = q.eval z := by
    intro z hz
    dsimp [t]
    rw [mul_pow, hs0sq, one_mul, hsq z hz]
  let r : ℝ := (ρ + R) / 2
  have hρr : ρ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr : 0 < r := hρ.trans_lt hρr
  let rnn : NNReal := ⟨r, hr.le⟩
  have hclosed : Metric.closedBall (0 : ℂ) r ⊆ U := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (Metric.mem_ball_zero_iff.mpr (hz.trans_lt hrR))
  have htclosed : DifferentiableOn ℂ t (Metric.closedBall (0 : ℂ) r) :=
    htdiff.mono hclosed
  have htps := htclosed.hasFPowerSeriesOnBall (show 0 < rnn by simpa [rnn] using hr)
  let c : ℕ → ℂ := fun n => iteratedDeriv n t 0 / (n.factorial : ℂ)
  have htanalytic : AnalyticAt ℂ t 0 := htdiff.analyticAt (hUo.mem_nhds hzeroU)
  have htc : htps.toFormalMultilinearSeries = FormalMultilinearSeries.ofScalars ℂ c := by
    rw [formalMultilinearSeries_eq_ofScalars_coeff]
    apply FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    funext n
    have hcanon := htanalytic.hasFPowerSeriesAt
    have heq := htps.hasFPowerSeriesAt.eq_formalMultilinearSeries hcanon
    have hn := congrArg (fun a : FormalMultilinearSeries ℂ ℂ ℂ => a.coeff n) heq
    simpa [c] using hn
  have hcsq : (PowerSeries.mk c) ^ 2 = (q : PowerSeries ℂ) := by
    rw [iteratedDeriv_div_factorial_sq htanalytic]
    · ext n
      simp only [PowerSeries.coeff_mk, Polynomial.coeff_toPowerSeries]
      have hqan : AnalyticAt ℂ (fun z => q.eval z) 0 := q.differentiable.analyticAt
      have hqcanon := hqan.hasFPowerSeriesAt
      -- The Taylor coefficients of a polynomial are its ordinary coefficients.
      have hqfinite : ∀ k, q.natDegree + 1 ≤ k →
          FormalMultilinearSeries.ofScalars ℂ q.coeff k = 0 := by
        intro k hk
        apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
        exact q.coeff_eq_zero_of_natDegree_lt (by omega)
      have hqsum : FormalMultilinearSeries.ofScalarsSum (E := ℂ) q.coeff =
          fun z => q.eval z := by
        funext z
        rw [FormalMultilinearSeries.ofScalars_sum_eq]
        rw [tsum_eq_sum q.support]
        · simp [Polynomial.eval_eq_sum]
        · intro k hk
          rw [q.coeff_eq_zero_of_not_mem_support hk, zero_smul]
      have hqexplicit : HasFPowerSeriesAt (fun z => q.eval z)
          (FormalMultilinearSeries.ofScalars ℂ q.coeff) 0 := by
        rw [← hqsum]
        exact ((FormalMultilinearSeries.ofScalars ℂ q.coeff).
          hasFiniteFPowerSeriesOnBall_of_finite hqfinite).hasFPowerSeriesAt
      have heq := hqcanon.eq_formalMultilinearSeries hqexplicit
      have hn := congrArg (fun a : FormalMultilinearSeries ℂ ℂ ℂ => a.coeff n) heq
      simpa using hn
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
      exact htsq z hz
  let Hℂ : PowerSeries ℂ := (polynomialSqrtSeries p).map (algebraMap ℝ ℂ)
  have hHsq : Hℂ ^ 2 = (q : PowerSeries ℂ) := by
    dsimp [Hℂ, q]
    rw [← map_pow, polynomialSqrtSeries_sq p hp0]
    simp
  have hCeq : PowerSeries.mk c = Hℂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcsq.trans hHsq.symm) with h | h
    · exact h
    · exfalso
      have hc0 := congrArg PowerSeries.constantCoeff h
      have ht0' : c 0 = 1 := by simp [c, ht0]
      simp [Hℂ, polynomialSqrtSeries_constantCoeff p hp0, ht0'] at hc0
  have hcoeff (n : ℕ) : c n =
      (PowerSeries.coeff n (polynomialSqrtSeries p) : ℂ) := by
    have hn := congrArg (PowerSeries.coeff n) hCeq
    simpa [Hℂ] using hn
  let τ : ℝ := (ρ + r) / 2
  have hρτ : ρ < τ := by dsimp [τ]; linarith
  have hτr : τ < r := by dsimp [τ]; linarith
  have hτ : 0 < τ := hρ.trans_lt hρτ
  let τnn : NNReal := ⟨τ, hτ.le⟩
  have hτradius : (τnn : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    rw [← htc]
    exact lt_of_lt_of_le (by simpa [τnn, rnn] using hτr) htps.r_le
  have hsumℂ := (FormalMultilinearSeries.ofScalars ℂ c).
    summable_norm_mul_pow hτradius
  have hsumℝ : Summable fun n =>
      ‖(FormalMultilinearSeries.ofScalars ℝ
        (fun k => PowerSeries.coeff k (polynomialSqrtSeries p))) n‖ * τ ^ n := by
    simpa only [FormalMultilinearSeries.ofScalars_norm, hcoeff, Complex.norm_real,
      Real.norm_eq_abs] using hsumℂ
  have hτle := (FormalMultilinearSeries.ofScalars ℝ
      (fun n => PowerSeries.coeff n (polynomialSqrtSeries p))).
    le_radius_of_summable_norm (r := τnn) (by simpa [τnn] using hsumℝ)
  exact lt_of_lt_of_le (by simpa [τnn] using hρτ) hτle

private theorem polynomialSqrtSeries_sum_sq
    (p : Polynomial ℝ) (x : ℝ)
    (hx : ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℝ
      (fun n => PowerSeries.coeff n (polynomialSqrtSeries p))).radius)
    (hp0 : p.eval 0 = 1) :
    FormalMultilinearSeries.ofScalarsSum (E := ℝ)
        (fun n => PowerSeries.coeff n (polynomialSqrtSeries p)) x ^ 2 = p.eval x := by
  let a : ℕ → ℝ := fun n => PowerSeries.coeff n (polynomialSqrtSeries p)
  let P : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hs : Summable fun n => ‖a n * x ^ n‖ := by
    simpa only [P, a, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      using P.summable_norm_apply hx
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  calc
    (∑' n, ∑ ij ∈ Finset.antidiagonal n,
        (a ij.1 * x ^ ij.1) * (a ij.2 * x ^ ij.2)) =
        ∑' n, PowerSeries.coeff n (polynomialSqrtSeries p ^ 2) * x ^ n := by
      apply tsum_congr
      intro n
      rw [PowerSeries.coeff_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [← pow_add, hij]
      ring
    _ = ∑' n, p.coeff n * x ^ n := by
      rw [polynomialSqrtSeries_sq p hp0]
      rfl
    _ = p.eval x := by
      rw [tsum_eq_sum p.support]
      · simp [Polynomial.eval_eq_sum]
      · intro n hn
        rw [p.coeff_eq_zero_of_not_mem_support hn, zero_mul]

/-- Inside a zero-free real interval, the canonical convergent square-root series takes the positive
square root at the right endpoint. -/
theorem polynomialSqrtSeries_sum_eq_sqrt_of_zero_free
    (p : Polynomial ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hp0 : p.eval 0 = 1)
    (hrad : ENNReal.ofReal ρ <
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n => PowerSeries.coeff n (polynomialSqrtSeries p))).radius)
    (hzero : ∀ x : ℝ, 0 ≤ x → x ≤ ρ → p.eval x ≠ 0) :
    FormalMultilinearSeries.ofScalarsSum (E := ℝ)
        (fun n => PowerSeries.coeff n (polynomialSqrtSeries p)) ρ = Real.sqrt (p.eval ρ) := by
  let a : ℕ → ℝ := fun n => PowerSeries.coeff n (polynomialSqrtSeries p)
  let P : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  let f : ℝ → ℝ := P.sum
  have hrad0 : 0 < P.radius := (ENNReal.ofReal_nonneg.trans_lt hrad)
  have hfps := P.hasFPowerSeriesOnBall hrad0
  have hI : Set.Icc (0 : ℝ) ρ ⊆ Metric.eball 0 P.radius := by
    intro x hx
    rw [Metric.mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx.1]
    exact (ENNReal.ofReal_le_ofReal hx.2).trans_lt hrad
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) ρ) :=
    hfps.continuousOn.mono hI
  have hsq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) ρ) : f x ^ 2 = p.eval x := by
    exact polynomialSqrtSeries_sum_sq p x (hI hx) hp0
  have hf0 : f 0 = 1 := by
    simp [f, P, a, polynomialSqrtSeries_constantCoeff p hp0,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hfρpos : 0 < f ρ := by
    have hfρne : f ρ ≠ 0 := by
      intro h
      have := hsq ρ ⟨hρ, le_rfl⟩
      rw [h, zero_pow (by norm_num : 2 ≠ 0)] at this
      exact hzero ρ hρ le_rfl this.symm
    by_contra h
    have hfρneg : f ρ < 0 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hfρne)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc'
      hρ hfcont ⟨hfρneg.le, by simpa [hf0]⟩
    have hpx := hsq x hx
    rw [hx0, zero_pow (by norm_num : 2 ≠ 0)] at hpx
    exact hzero x hx.1 hx.2 hpx.symm
  have hsqρ := hsq ρ ⟨hρ, le_rfl⟩
  rw [← hsqρ, Real.sqrt_sq_eq_abs, abs_of_pos hfρpos]
  rfl

/-- The formal square root of `1 - X / ρ` with constant coefficient `1`. -/
noncomputable def sqrtOneSubSeries (ρ : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (-ρ⁻¹) (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ))

/-- The defining square identity for `sqrtOneSubSeries`. -/
theorem sqrtOneSubSeries_sq (ρ : ℝ) :
    sqrtOneSubSeries ρ ^ 2 = 1 - PowerSeries.C ρ⁻¹ * PowerSeries.X := by
  let B : PowerSeries ℝ := PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)
  have hB : B ^ 2 = 1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num [B]
    simpa using (PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  have h := congrArg (PowerSeries.rescale (-ρ⁻¹)) hB
  simpa only [sqrtOneSubSeries, B, map_pow, map_add, map_one, PowerSeries.rescale_X,
    map_neg, map_inv₀, map_one, neg_mul, one_mul, ← sub_eq_add_neg] using h

/-- A closed form for the positive-half binomial coefficient. -/
private theorem four_pow_mul_choose_pos_half_succ (d : ℕ) :
    (4 : ℝ) ^ (d + 1) * Ring.choose (1 / 2 : ℝ) (d + 1) =
      (-1) ^ d * ((d + 1).centralBinom : ℝ) / (2 * (d : ℝ) + 1) := by
  induction d with
  | zero => norm_num [Nat.centralBinom]
  | succ d ih =>
      have hchoose := Ring.choose_smul_choose (1 / 2 : ℝ) (show 1 ≤ d + 2 by omega)
      simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        Ring.choose_one_right, Nat.add_sub_cancel] at hchoose
      have hchoose' : Ring.choose (1 / 2 : ℝ) (d + 2) =
          (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2))) *
            Ring.choose (1 / 2 : ℝ) (d + 1) := by
        apply (eq_div_iff (by positivity : (2 * ((d : ℝ) + 2)) ≠ 0)).2
        linear_combination 2 * hchoose
      have hcentral : ((d : ℝ) + 2) * ((d + 2).centralBinom : ℝ) =
          2 * (2 * (d : ℝ) + 3) * ((d + 1).centralBinom : ℝ) := by
        have h := Nat.succ_mul_centralBinom_succ (d + 1)
        exact_mod_cast h
      rw [hchoose', pow_succ]
      calc
        4 ^ (d + 1) * 4 *
              (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2)) *
                Ring.choose (1 / 2 : ℝ) (d + 1)) =
            (4 ^ (d + 1) * Ring.choose (1 / 2 : ℝ) (d + 1)) *
              (-(2 * (d : ℝ) + 1) * 2 / ((d : ℝ) + 2)) := by ring
        _ = ((-1 : ℝ) ^ d * ((d + 1).centralBinom : ℝ) /
              (2 * (d : ℝ) + 1)) *
              (-(2 * (d : ℝ) + 1) * 2 / ((d : ℝ) + 2)) := by rw [ih]
        _ = (-1 : ℝ) ^ (d + 1) * ((d + 2).centralBinom : ℝ) /
              (2 * ((d + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          have h₁ : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
          have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
          have h₃ : 2 * (d : ℝ) + 3 ≠ 0 := by positivity
          field_simp
          rw [pow_succ]
          linear_combination -2 * hcentral

/-- Coefficients of `sqrtOneSubSeries` after the constant term. -/
theorem coeff_sqrtOneSubSeries_succ (ρ : ℝ) (d : ℕ) :
    PowerSeries.coeff (d + 1) (sqrtOneSubSeries ρ) =
      -((d + 1).centralBinom : ℝ) /
        ((4 : ℝ) ^ (d + 1) * (2 * (d : ℝ) + 1)) * ρ⁻¹ ^ (d + 1) := by
  simp only [sqrtOneSubSeries, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, neg_pow]
  have hfour : (4 : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hchoose := four_pow_mul_choose_pos_half_succ d
  apply (mul_left_cancel₀ hfour)
  rw [mul_assoc, hchoose]
  field_simp
  rw [← pow_add]
  simp only [Nat.add_self, pow_succ, Even.neg_one_pow, one_mul]
  ring

/-- The coefficients of `sqrtOneSubSeries ρ` have the universal square-root asymptotic. -/
theorem coeff_sqrtOneSubSeries_isEquivalent (ρ : ℝ) (hρ : 0 < ρ) :
    (fun n : ℕ => PowerSeries.coeff n (sqrtOneSubSeries ρ)) ~[atTop]
      fun n : ℕ => -(1 / (2 * Real.sqrt Real.pi)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ ^ n := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hcat := MetaMathlibExt.tendsto_catalan_mul_nat_sqrt_div_four_pow
  have hlin : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) - 1))
      atTop (nhds 1) := by
    have hnum : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add_const_right 1).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
    have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) - 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).sub_const 1
    convert hnum.atTop_div hden using 1 <;> norm_num
  have hlim := hcat.mul hlin
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [coeff_sqrtOneSubSeries_succ]
  have hnpos : (0 : ℝ) < d + 1 := by positivity
  have hρpow : ρ⁻¹ ^ (d + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hρ.ne')
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hn32 : ((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
      ((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (Real.pi * ((d + 1 : ℕ) : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le]
  have hpowneg : (((d + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
      (((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hnpos.le]
  rw [hpowneg, hn32, hsqrt]
  have hn0 : (((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hsqrtn0 : Real.sqrt (((d + 1 : ℕ) : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.2 hnpos.ne'
  field_simp
  rw [Nat.succ_mul_catalan_eq_centralBinom]
  ring

/-- The consecutive-coefficient ratio of the square-root singular factor tends to `ρ`. -/
theorem tendsto_coeff_sqrtOneSubSeries_ratio (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto
      (fun n : ℕ =>
        PowerSeries.coeff (n - 1) (sqrtOneSubSeries ρ) /
          PowerSeries.coeff n (sqrtOneSubSeries ρ))
      atTop (nhds ρ) := by
  have hrat : Tendsto (fun n : ℕ =>
      2 * (n : ℝ) / (2 * (n : ℝ) - 3)) atTop (nhds 1) := by
    convert (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2) |>.sub_const 3) using 1 <;>
      norm_num
  have h := tendsto_const_nhds.mul hrat
  convert h using 1
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + d - 1 = d + 1 by omega,
    coeff_sqrtOneSubSeries_succ, coeff_sqrtOneSubSeries_succ]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hc1 : (((d + 1).centralBinom : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (d + 1)
  have hc2 : (((d + 2).centralBinom : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (d + 2)
  have hrec : ((d + 2 : ℕ) : ℝ) * ((d + 2).centralBinom : ℝ) =
      2 * (2 * ((d + 1 : ℕ) : ℝ) + 1) * ((d + 1).centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (d + 1)
  push_cast at hrec ⊢
  field_simp
  linear_combination 4 * ρ * hrec

/-- Bender transfer through the square-root singular factor. If `A` has radius strictly larger
than `ρ` and `A(ρ) ≠ 0`, then the coefficients of
`A(X) √(1 - X / ρ)` have the expected `n⁻³ᐟ² ρ⁻ⁿ` asymptotic. -/
theorem bender_sqrtOneSub_coefficient_asymptotic
    (a : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρrad : ENNReal.ofReal ρ < (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (haρ : FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ ≠ 0) :
    (fun n : ℕ => PowerSeries.coeff n
      (PowerSeries.mk a * sqrtOneSubSeries ρ)) ~[atTop]
      fun n : ℕ =>
        FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ *
          (-(1 / (2 * Real.sqrt Real.pi)) *
            (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ ^ n) := by
  let ρnn : NNReal := ⟨ρ, hρ.le⟩
  have hbnz : ∀ᶠ n : ℕ in atTop,
      PowerSeries.coeff n (sqrtOneSubSeries ρ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [coeff_sqrtOneSubSeries_succ]
    have hc : (((d + 1).centralBinom : ℝ)) ≠ 0 := by
      exact_mod_cast Nat.centralBinom_ne_zero (d + 1)
    positivity
  have hb :=
    BenderProductCoefficient.bender_product_coefficient_asymptotic_general
      a (fun n => PowerSeries.coeff n (sqrtOneSubSeries ρ))
      (FormalMultilinearSeries.ofScalars ℝ a).radius ρnn rfl
      (by simpa [ρnn] using hρrad) hbnz
      (by simpa [ρnn] using tendsto_coeff_sqrtOneSubSeries_ratio ρ hρ)
      (by simpa [ρnn] using haρ)
  have hs := coeff_sqrtOneSubSeries_isEquivalent ρ hρ
  have hc : (fun _n : ℕ => FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ) ~[atTop]
      (fun _n : ℕ => FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ) :=
    Asymptotics.IsEquivalent.refl
  exact hb.trans (hc.mul hs)

end

end MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer
