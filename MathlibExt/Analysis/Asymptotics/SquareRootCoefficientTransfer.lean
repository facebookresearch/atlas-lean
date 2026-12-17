/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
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

open Filter Asymptotics
open scoped ENNReal Topology

namespace MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer

@[expose] public section

/-- For every real polynomial `p`, substitute `p - 1` into the binomial series for
`(1 + X)^(1/2)`. When `p(0) = 1`, this is the branch with constant coefficient `1` whose square is
`p`.

Source: derived here from the formal binomial series. -/
noncomputable def polynomialSqrtSeries (p : Polynomial ℝ) : PowerSeries ℝ :=
  (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst ((p : PowerSeries ℝ) - 1)

/-- If `p(0) = 1`, then `(polynomialSqrtSeries p)^2 = p` as formal power series.

Source: derived here from the formal binomial-series identity. -/
theorem polynomialSqrtSeries_sq (p : Polynomial ℝ) (hp0 : p.eval 0 = 1) :
    polynomialSqrtSeries p ^ 2 = (p : PowerSeries ℝ) := by
  let u : PowerSeries ℝ := (p : PowerSeries ℝ) - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    change p.coeff 0 - 1 = 0
    rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
    norm_num
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hB : (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)) ^ 2 =
      1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num
    simpa using (PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  change (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst u ^ 2 = _
  rw [← PowerSeries.subst_pow hu, hB, PowerSeries.subst_add hu, PowerSeries.subst_X hu]
  change PowerSeries.subst u (PowerSeries.C 1) + u = (p : PowerSeries ℝ)
  rw [PowerSeries.subst_C]
  simp [u]

/-- If `p(0) = 1`, then `polynomialSqrtSeries p` has constant coefficient `1`.

Source: derived here from substitution into the formal binomial series. -/
theorem polynomialSqrtSeries_constantCoeff (p : Polynomial ℝ) (hp0 : p.eval 0 = 1) :
    PowerSeries.constantCoeff (polynomialSqrtSeries p) = 1 := by
  let u : PowerSeries ℝ := (p : PowerSeries ℝ) - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    change p.coeff 0 - 1 = 0
    rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
    norm_num
  simp only [polynomialSqrtSeries]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst u (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ))) = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu0]
  simp

private theorem iteratedDeriv_div_factorial_sq
    {s G : ℂ → ℂ} (hs : AnalyticAt ℂ s 0)
    (hsq : ∀ᶠ z in 𝓝 (0 : ℂ), s z ^ 2 = G z) :
    (PowerSeries.mk fun n => iteratedDeriv n s 0 / (n.factorial : ℂ)) ^ 2 =
      PowerSeries.mk fun n => iteratedDeriv n G 0 / (n.factorial : ℂ) := by
  rw [pow_two]
  ext n
  rw [PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hmul := iteratedDeriv_mul (n := n) hs.contDiffAt hs.contDiffAt
  have hevent : (s * s) =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [hsq] with z hz
    simpa [Pi.mul_apply, pow_two] using hz
  have heq : iteratedDeriv n (s * s) 0 = iteratedDeriv n G 0 :=
    hevent.iteratedDeriv_eq n
  simp only [Nat.succ_eq_add_one]
  rw [heq] at hmul
  rw [hmul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by
    have hil : i < n + 1 := Finset.mem_range.mp hi
    omega
  rw [Nat.cast_choose ℂ hin]
  have hfi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hfni : ((n - i).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (n - i).factorial_ne_zero
  field_simp

/-- If a real polynomial has constant coefficient `1` and no complex zero in a disk of radius `R`,
then its canonical formal square root has radius strictly larger than every nonnegative `ρ < R`.

Source: derived here using a holomorphic square root and its Taylor series. -/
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
  have hUc : IsSimplyConnected U := by
    let _ : ContractibleSpace U := Metric.contractibleSpace_ball hR
    change SimplyConnectedSpace U
    exact inferInstance
  have hqdiff : DifferentiableOn ℂ (fun z => q.eval z) U :=
    (AnalyticOn.eval_polynomial q).differentiableOn.mono (Set.subset_univ U)
  have hqzero : ∀ z ∈ U, q.eval z ≠ 0 := by
    intro z hz
    exact hzero z (by simpa [U, q] using hz)
  obtain ⟨s, hsdiff, hsq⟩ :=
    MathlibExt.Analysis.Complex.HolomorphicRoot.exists_holomorphic_sqrt
      hUo hUc hqdiff hqzero
  have hzeroU : (0 : ℂ) ∈ U := by simp [U, hR]
  have hs0sq : s 0 ^ 2 = 1 := by
    rw [hsq 0 hzeroU]
    dsimp [q]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ 0) p = 1
    rw [Polynomial.eval₂_at_apply, hp0]
    norm_num
  let t : ℂ → ℂ := fun z => s 0 * s z
  have htdiff : DifferentiableOn ℂ t U :=
    (differentiableOn_const (s 0)).mul hsdiff
  have ht0 : t 0 = 1 := by
    change s 0 * s 0 = 1
    simpa only [pow_two] using hs0sq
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
    change z ∈ Metric.ball (0 : ℂ) R
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hrR
  have htclosed : DifferentiableOn ℂ t (Metric.closedBall (0 : ℂ) r) :=
    htdiff.mono hclosed
  have hrnn : 0 < rnn := by exact_mod_cast hr
  have htps := htclosed.hasFPowerSeriesOnBall hrnn
  let c : ℕ → ℂ := fun n => iteratedDeriv n t 0 / (n.factorial : ℂ)
  have htanalytic : AnalyticAt ℂ t 0 := htdiff.analyticAt (hUo.mem_nhds hzeroU)
  have htc : cauchyPowerSeries t 0 (rnn : ℝ) =
      FormalMultilinearSeries.ofScalars ℂ c := by
    simpa [c] using htps.hasFPowerSeriesAt.eq_formalMultilinearSeries
      htanalytic.hasFPowerSeriesAt
  have hcsq : (PowerSeries.mk c) ^ 2 = (q : PowerSeries ℂ) := by
    rw [iteratedDeriv_div_factorial_sq htanalytic]
    · ext n
      simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe]
      have hqan : AnalyticAt ℂ (fun z => q.eval z) 0 :=
        (AnalyticOnNhd.eval_polynomial q) 0 (Set.mem_univ 0)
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
        rw [tsum_eq_sum (s := q.support)]
        · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
          rfl
        · intro k hk
          have hk0 : q.coeff k = 0 := by
            simpa [Polynomial.mem_support_iff] using hk
          rw [hk0, zero_smul]
      have hqexplicit : HasFPowerSeriesAt (fun z => q.eval z)
          (FormalMultilinearSeries.ofScalars ℂ q.coeff) 0 := by
        rw [← hqsum]
        exact ((FormalMultilinearSeries.ofScalars ℂ q.coeff).hasFiniteFPowerSeriesOnBall_of_finite
          hqfinite).hasFPowerSeriesAt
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
      have hc0 := congrArg (PowerSeries.coeff 0) h
      have ht0' : c 0 = 1 := by simp [c, ht0]
      have hH0 : PowerSeries.coeff 0 Hℂ = 1 := by
        change ((PowerSeries.coeff 0 (polynomialSqrtSeries p) : ℝ) : ℂ) = 1
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          polynomialSqrtSeries_constantCoeff p hp0]
        norm_num
      simp only [PowerSeries.coeff_mk, map_neg] at hc0
      rw [ht0', hH0] at hc0
      norm_num at hc0
  have hcoeff (n : ℕ) : c n =
      ((PowerSeries.coeff n (polynomialSqrtSeries p) : ℝ) : ℂ) := by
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
    have hτrnn : τnn < rnn := by exact_mod_cast hτr
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hτrnn) htps.r_le
  have hsumℂ := (FormalMultilinearSeries.ofScalars ℂ c).summable_norm_mul_pow hτradius
  have hsumℝ : Summable fun n =>
      ‖(FormalMultilinearSeries.ofScalars ℝ
        (fun k => PowerSeries.coeff k (polynomialSqrtSeries p))) n‖ * (τnn : ℝ) ^ n := by
    simpa only [FormalMultilinearSeries.ofScalars_norm, hcoeff, Complex.norm_real,
      Real.norm_eq_abs] using hsumℂ
  have hτle := (FormalMultilinearSeries.ofScalars ℝ
      (fun n => PowerSeries.coeff n (polynomialSqrtSeries p))).le_radius_of_summable_norm
        (r := τnn) hsumℝ
  have hρτenn : ENNReal.ofReal ρ < (τnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_lt_coe_iff hρ]
    change ρ < τ
    exact hρτ
  exact hρτenn.trans_le hτle

private theorem polynomialSqrtSeries_sum_sq
    (p : Polynomial ℝ) (x : ℝ)
    (hx : ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℝ
      (fun n => PowerSeries.coeff n (polynomialSqrtSeries p))).radius)
    (hp0 : p.eval 0 = 1) :
    FormalMultilinearSeries.ofScalarsSum (E := ℝ)
        (fun n => PowerSeries.coeff n (polynomialSqrtSeries p)) x ^ 2 = p.eval x := by
  let a : ℕ → ℝ := fun n => PowerSeries.coeff n (polynomialSqrtSeries p)
  let P : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hx' : x ∈ Metric.eball (0 : ℝ) P.radius := mem_eball_zero_iff.2 hx
  have hs : Summable fun n => ‖a n * x ^ n‖ := by
    simpa only [P, a, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      using P.summable_norm_apply hx'
  rw [FormalMultilinearSeries.ofScalars_sum_eq, pow_two]
  simp only [smul_eq_mul]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  calc
    (∑' n, ∑ ij ∈ Finset.antidiagonal n,
        (a ij.1 * x ^ ij.1) * (a ij.2 * x ^ ij.2)) =
        ∑' n, PowerSeries.coeff n (polynomialSqrtSeries p ^ 2) * x ^ n := by
      apply tsum_congr
      intro n
      dsimp [a]
      rw [pow_two, PowerSeries.coeff_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      calc
        (PowerSeries.coeff ij.1 (polynomialSqrtSeries p) * x ^ ij.1) *
              (PowerSeries.coeff ij.2 (polynomialSqrtSeries p) * x ^ ij.2) =
            PowerSeries.coeff ij.1 (polynomialSqrtSeries p) *
              PowerSeries.coeff ij.2 (polynomialSqrtSeries p) *
                (x ^ ij.1 * x ^ ij.2) := by ring
        _ = PowerSeries.coeff ij.1 (polynomialSqrtSeries p) *
              PowerSeries.coeff ij.2 (polynomialSqrtSeries p) * x ^ n := by
          rw [← pow_add, hij]
    _ = ∑' n, p.coeff n * x ^ n := by
      rw [polynomialSqrtSeries_sq p hp0]
      apply tsum_congr
      intro n
      rw [Polynomial.coeff_coe]
    _ = p.eval x := by
      rw [tsum_eq_sum (s := p.support)]
      · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      · intro n hn
        have hn0 : p.coeff n = 0 := by
          simpa [Polynomial.mem_support_iff] using hn
        rw [hn0, zero_mul]

/-- If `p(0) = 1`, `0 ≤ ρ`, the canonical square-root series converges at `ρ` within its radius,
and `p` has no zero on `[0, ρ]`, then its sum at `ρ` is `√(p(ρ))`.

Source: derived here from the square identity and continuity on `[0, ρ]`. -/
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
  have hrad0 : 0 < P.radius := (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ρ).trans_lt hrad
  have hfps := P.hasFPowerSeriesOnBall hrad0
  have hI : Set.Icc (0 : ℝ) ρ ⊆ Metric.eball 0 P.radius := by
    intro x hx
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx.1]
    exact (ENNReal.ofReal_le_ofReal hx.2).trans_lt hrad
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) ρ) :=
    hfps.continuousOn.mono hI
  have hsq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) ρ) : f x ^ 2 = p.eval x := by
    exact polynomialSqrtSeries_sum_sq p x (mem_eball_zero_iff.mp (hI hx)) hp0
  have hf0 : f 0 = 1 := by
    have h0 := hfps.coeff_zero (fun i : Fin 0 => nomatch i)
    calc
      f 0 = a 0 := by
        symm
        simpa [f, P, FormalMultilinearSeries.ofScalars_apply_eq] using h0
      _ = 1 := by
        dsimp [a]
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          polynomialSqrtSeries_constantCoeff p hp0]
  have hfρpos : 0 < f ρ := by
    have hfρne : f ρ ≠ 0 := by
      intro h
      have := hsq ρ ⟨hρ, le_rfl⟩
      rw [h, zero_pow (by norm_num : 2 ≠ 0)] at this
      exact hzero ρ hρ le_rfl this.symm
    by_contra h
    have hfρneg : f ρ < 0 := lt_of_le_of_ne (le_of_not_gt h) hfρne
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc'
      hρ hfcont ⟨hfρneg.le, by simp [hf0]⟩
    have hpx := hsq x hx
    rw [hx0, zero_pow (by norm_num : 2 ≠ 0)] at hpx
    exact hzero x hx.1 hx.2 hpx.symm
  have hsqρ := hsq ρ ⟨hρ, le_rfl⟩
  rw [← hsqρ, Real.sqrt_sq_eq_abs, abs_of_pos hfρpos]
  rfl

/-- The binomial series for `(1 - ρ⁻¹ X)^(1/2)` with constant coefficient `1`. When `ρ = 0`,
so that `ρ⁻¹ = 0`, this series is `1`.

Source: derived here from the formal binomial series. -/
noncomputable def sqrtOneSubSeries (ρ : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (-ρ⁻¹) (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ))

/-- `(sqrtOneSubSeries ρ)^2 = 1 - ρ⁻¹ X`.

Source: derived here from the formal binomial-series identity. -/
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
      have hchoose := Ring.choose_smul_choose (R := ℝ) (1 / 2 : ℝ)
        (n := d + 2) (k := d + 1) (by omega)
      simp only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add] at hchoose
      have hsub : d + 2 - (d + 1) = 1 := by omega
      rw [hsub, Ring.choose_one_right] at hchoose
      have hchoose' : Ring.choose (1 / 2 : ℝ) (d + 2) =
          (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2))) *
            Ring.choose (1 / 2 : ℝ) (d + 1) := by
        have hden : (d : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hden]
        linear_combination 2 * hchoose
      have hcentral : ((d : ℝ) + 2) * ((d + 2).centralBinom : ℝ) =
          2 * (2 * (d : ℝ) + 3) * ((d + 1).centralBinom : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ (d + 1)
      rw [hchoose', pow_succ]
      calc
        4 ^ (d + 1) * 4 *
              (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2)) *
                Ring.choose (1 / 2 : ℝ) (d + 1)) =
            (4 ^ (d + 1) * Ring.choose (1 / 2 : ℝ) (d + 1)) *
              (4 * (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2)))) := by ring
        _ = ((-1 : ℝ) ^ d * ((d + 1).centralBinom : ℝ) /
              (2 * (d : ℝ) + 1)) *
              (4 * (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2)))) := by rw [ih]
        _ = (-1 : ℝ) ^ (d + 1) * ((d + 2).centralBinom : ℝ) /
              (2 * ((d + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [pow_succ]
          have h₁ : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
          have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
          have h₃ : 2 * (d : ℝ) + 3 ≠ 0 := by positivity
          field_simp
          linear_combination 2 * hcentral

/-- For every `d`, the coefficient of `X^(d+1)` in `sqrtOneSubSeries ρ` is
`-centralBinom(d+1) / (4^(d+1) * (2*d+1)) * ρ⁻¹^(d+1)`.

Source: derived here from the half-binomial coefficients and the central-binomial recurrence. -/
theorem coeff_sqrtOneSubSeries_succ (ρ : ℝ) (d : ℕ) :
    PowerSeries.coeff (d + 1) (sqrtOneSubSeries ρ) =
      -((d + 1).centralBinom : ℝ) /
        ((4 : ℝ) ^ (d + 1) * (2 * (d : ℝ) + 1)) * ρ⁻¹ ^ (d + 1) := by
  rw [sqrtOneSubSeries, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one]
  have hfour : (4 : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hchoose := four_pow_mul_choose_pos_half_succ d
  have hsign : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ d = -1 := by
    rw [← pow_add]
    conv_lhs => rw [show d + 1 + d = 2 * d + 1 by omega]
    rw [pow_add, pow_mul]
    norm_num
  have hchoose' : Ring.choose (1 / 2 : ℝ) (d + 1) =
      ((-1) ^ d * ((d + 1).centralBinom : ℝ) / (2 * (d : ℝ) + 1)) /
        (4 : ℝ) ^ (d + 1) := by
    apply (eq_div_iff hfour).2
    rw [mul_comm]
    exact hchoose
  rw [hchoose']
  field_simp
  rw [neg_pow]
  calc
    (-1 : ℝ) ^ (d + 1) * (1 / ρ) ^ (d + 1) * (-1 : ℝ) ^ d *
        ((d + 1).centralBinom : ℝ) =
      ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ d) *
        (((d + 1).centralBinom : ℝ) * (1 / ρ) ^ (d + 1)) := by ring
    _ = -(((d + 1).centralBinom : ℝ) * (1 / ρ) ^ (d + 1)) := by rw [hsign]; ring

/-- If `0 < ρ`, then `[X^n] sqrtOneSubSeries ρ` is asymptotic to
`-(1 / (2 * √π)) * n^(-3/2) * ρ⁻ⁿ`.

Source: derived here from the first-order Catalan asymptotic. -/
theorem coeff_sqrtOneSubSeries_isEquivalent (ρ : ℝ) (hρ : 0 < ρ) :
    (fun n : ℕ => PowerSeries.coeff n (sqrtOneSubSeries ρ)) ~[atTop]
      fun n : ℕ => -(1 / (2 * Real.sqrt Real.pi)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ ^ n := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hcat := MetaMathlibExt.tendsto_catalan_mul_nat_sqrt_div_four_pow
  have hlin : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) - 1))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    have hnum := htwo.add (htwo.mul hinv)
    have hden := htwo.sub hinv
    have h := hnum.div hden (by norm_num : (2 : ℝ) - 0 ≠ 0)
    have h' := h.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      change (2 + 2 * (n : ℝ)⁻¹) / (2 - (n : ℝ)⁻¹) =
        2 * ((n : ℝ) + 1) / (2 * (n : ℝ) - 1)
      field_simp)
    norm_num at h'
    exact h'
  have hlim : Tendsto
      (fun n : ℕ =>
        ((catalan n : ℝ) * ((n : ℝ) * Real.sqrt (Real.pi * n)) /
            (4 : ℝ) ^ n) *
          (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) - 1)))
      atTop (nhds 1) := by
    simpa using hcat.mul hlin
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Pi.div_apply]
  rw [show 1 + d = d + 1 by omega, coeff_sqrtOneSubSeries_succ]
  have hnpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hρpow : ρ⁻¹ ^ (d + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hρ.ne')
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hn32 : ((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
      ((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hnpos 1 (1 / 2), Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (Real.pi * ((d + 1 : ℕ) : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le]
  have hpowneg : (((d + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
      (((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hnpos.le (3 / 2)]
  rw [hpowneg, hn32, hsqrt]
  have hn0 : (((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hsqrtn0 : Real.sqrt (((d + 1 : ℕ) : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.2 hnpos
  have hdeneq : 2 * (((d + 1 : ℕ) : ℝ)) - 1 = 2 * (d : ℝ) + 1 := by
    push_cast
    ring
  rw [hdeneq]
  field_simp
  rw [mul_comm]
  exact_mod_cast succ_mul_catalan_eq_centralBinom (d + 1)

/-- If `0 < ρ`, then `[X^(n-1)] sqrtOneSubSeries ρ / [X^n] sqrtOneSubSeries ρ → ρ`.

Source: derived here from the explicit coefficient formula. -/
theorem tendsto_coeff_sqrtOneSubSeries_ratio (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto
      (fun n : ℕ =>
        PowerSeries.coeff (n - 1) (sqrtOneSubSeries ρ) /
          PowerSeries.coeff n (sqrtOneSubSeries ρ))
      atTop (nhds ρ) := by
  have hrat : Tendsto (fun n : ℕ =>
      2 * (n : ℝ) / (2 * (n : ℝ) - 3)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    have hthree : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (nhds 3) := tendsto_const_nhds
    have hden := htwo.sub (hthree.mul hinv)
    have h := htwo.div hden (by norm_num : (2 : ℝ) - 3 * 0 ≠ 0)
    have h' := h.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      change 2 / (2 - 3 * (n : ℝ)⁻¹) =
        2 * (n : ℝ) / (2 * (n : ℝ) - 3)
      field_simp)
    norm_num at h'
    exact h'
  have hconst : Tendsto (fun _ : ℕ => ρ) atTop (nhds ρ) := tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ => ρ * (2 * (n : ℝ) / (2 * (n : ℝ) - 3)))
      atTop (nhds ρ) := by
    simpa using hconst.mul hrat
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + d - 1 = d + 1 by omega,
    show 2 + d = (d + 1) + 1 by omega,
    coeff_sqrtOneSubSeries_succ, coeff_sqrtOneSubSeries_succ]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hc1 : (((d + 1).centralBinom : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (d + 1)
  have hc2 : (((d + 2).centralBinom : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (d + 2)
  have hrec : ((d + 2 : ℕ) : ℝ) * ((d + 2).centralBinom : ℝ) =
      2 * (2 * ((d + 1 : ℕ) : ℝ) + 1) * ((d + 1).centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (d + 1)
  have hb2 :
      -((d + 2).centralBinom : ℝ) /
        ((4 : ℝ) ^ (d + 2) * (2 * ((d + 1 : ℕ) : ℝ) + 1)) *
          ρ⁻¹ ^ (d + 2) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hc2) ?_) ?_
    · positivity
    · exact pow_ne_zero _ (inv_ne_zero hρ0)
  apply (eq_div_iff hb2).2
  push_cast at hrec ⊢
  have hp4 : (4 : ℝ) ^ (d + 2) = 4 ^ (d + 1) * 4 := by
    rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]
  have hpρ : ρ⁻¹ ^ (d + 2) = ρ⁻¹ ^ (d + 1) * ρ⁻¹ := by
    rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]
  rw [hp4, hpρ]
  have hd1 : 2 * (d : ℝ) + 1 ≠ 0 := by positivity
  have hd1c : 1 + (d : ℝ) * 2 ≠ 0 := by positivity
  have hd3 : 2 * (d : ℝ) + 3 ≠ 0 := by positivity
  have hdeneq : 2 * ((d : ℝ) + 1 + 1) - 3 = 2 * (d : ℝ) + 1 := by ring
  rw [hdeneq]
  simp only [inv_eq_one_div]
  field_simp [hρ0, hc1, hc2, hd1, hd1c, hd3]
  linear_combination -2 * hrec

/-- Let `A(z) = ∑ a_n z^n`. If `0 < ρ`, the radius of `A` is strictly larger than `ρ`, and
`A(ρ) ≠ 0`, then `[X^n](A(X) * sqrtOneSubSeries ρ)` is asymptotic to
`A(ρ) * (-(1 / (2 * √π)) * n^(-3/2) * ρ⁻ⁿ)`.

Source: derived here from Bender's product lemma and the square-root coefficient asymptotic. -/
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
    rw [show 1 + d = d + 1 by omega, coeff_sqrtOneSubSeries_succ]
    have hc : (((d + 1).centralBinom : ℝ)) ≠ 0 := by
      exact_mod_cast Nat.centralBinom_ne_zero (d + 1)
    refine mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hc) ?_) ?_
    · positivity
    · exact pow_ne_zero _ (inv_ne_zero hρ.ne')
  have hρrad' : (ρnn : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal ρ < (FormalMultilinearSeries.ofScalars ℝ a).radius
    exact hρrad
  have hratio' : Tendsto
      (fun n => PowerSeries.coeff (n - 1) (sqrtOneSubSeries ρ) /
        PowerSeries.coeff n (sqrtOneSubSeries ρ))
      atTop (nhds (ρnn : ℝ)) := by
    change Tendsto
      (fun n => PowerSeries.coeff (n - 1) (sqrtOneSubSeries ρ) /
        PowerSeries.coeff n (sqrtOneSubSeries ρ))
      atTop (nhds ρ)
    exact tendsto_coeff_sqrtOneSubSeries_ratio ρ hρ
  have haρ' : FormalMultilinearSeries.ofScalarsSum (E := ℝ) a (ρnn : ℝ) ≠ 0 := by
    change FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ ≠ 0
    exact haρ
  have hb :=
    BenderProductCoefficient.bender_product_coefficient_asymptotic_general
      a (fun n => PowerSeries.coeff n (sqrtOneSubSeries ρ))
      (FormalMultilinearSeries.ofScalars ℝ a).radius ρnn rfl
      hρrad' hbnz hratio' haρ'
  have hmk : PowerSeries.mk (fun n => PowerSeries.coeff n (sqrtOneSubSeries ρ)) =
      sqrtOneSubSeries ρ := by
    ext n
    rw [PowerSeries.coeff_mk]
  rw [hmk] at hb
  have hs := coeff_sqrtOneSubSeries_isEquivalent ρ hρ
  have hc : (fun _n : ℕ => FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ) ~[atTop]
      (fun _n : ℕ => FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ) :=
    Asymptotics.IsEquivalent.refl
  exact hb.trans (hc.mul hs)

end

end MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer
