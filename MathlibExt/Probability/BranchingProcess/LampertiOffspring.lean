/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lamperti's power-law offspring generating function

The finite-mean law of exponent between one and two is specified by its PGF on the unit
interval. Generalized binomial coefficients describe its expansion at zero.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace MathlibExt.Probability

/-- The Lamperti PGF condition for a measure $\nu$ on offspring counts: $1<\gamma<2$,
$0<C$, $\mu-1<C<\mu/\gamma$ and $\int z^k\,d\nu(k)=1-\mu(1-z)+C(1-z)^\gamma$ for
$0\le z\le1$. The condition is used with a probability measure; positivity of $C$ excludes
the affine, finite-variance case.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Model 2. -/
structure HasLampertiPGF (ν : Measure ℕ) (μ C γ : ℝ) : Prop where
  exponent : γ ∈ Ioo 1 2
  coefficient_pos : 0 < C
  coefficient_lower : μ - 1 < C
  coefficient_upper : C < μ / γ
  pgf_eq : EqOn (pgf id ν) (fun z => 1 - μ * (1 - z) + C * (1 - z) ^ γ) (Icc 0 1)

/-- For a measure with Lamperti PGF ($1<\gamma<2$, $C>0$, $\mu-1<C<\mu/\gamma$), the real
mass of zero offspring is $1-\mu+C$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, equation (2). -/
theorem HasLampertiPGF.mass_zero {ν : Measure ℕ} {μ C γ : ℝ} (h : HasLampertiPGF ν μ C γ) :
    ν.real {0} = 1 - μ + C := by
  have he := h.pgf_eq (show (0 : ℝ) ∈ Icc 0 1 by simp)
  simpa [pgf_zero id ν measurable_id] using he

/-- At the right endpoint of $[0,1]$ the derivative from within the interval of a Lamperti
PGF is $\mu$, assuming $1<\gamma<2$, $C>0$, $\mu-1<C<\mu/\gamma$ and the defining PGF
identity on that interval.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Model 2. -/
theorem HasLampertiPGF.derivative_one {ν : Measure ℕ} {μ C γ : ℝ} (h : HasLampertiPGF ν μ C γ) :
    HasDerivWithinAt (pgf id ν) μ (Icc 0 1) 1 := by
  have hd : HasDerivAt (fun z : ℝ => 1 - z) (-1) 1 := (hasDerivAt_id 1).const_sub 1
  have hpow := hd.rpow_const (p := γ) (Or.inr h.exponent.1.le)
  have he := ((hd.const_mul μ).const_sub 1).add (hpow.const_mul C)
  refine (he.hasDerivWithinAt.congr (fun _ hx => h.pgf_eq hx) (h.pgf_eq (by simp))).congr_deriv ?_
  simp [Real.zero_rpow (sub_ne_zero.mpr h.exponent.1.ne')]

/-- The extended mean of a probability law on offspring counts with Lamperti PGF is
$\operatorname{ofReal}(\mu)$; in particular, it is finite. Here $1<\gamma<2$, $C>0$,
$\mu-1<C<\mu/\gamma$, and the PGF on $[0,1]$ is $1-\mu(1-z)+C(1-z)^\gamma$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Model 2. -/
theorem HasLampertiPGF.mean_eq {ν : Measure ℕ} [IsProbabilityMeasure ν] {μ C γ : ℝ}
    (h : HasLampertiPGF ν μ C γ) : GaltonWatson.mean ν = ENNReal.ofReal μ :=
  GaltonWatson.mean_eq_of_hasDerivWithinAt_pgf_one ν h.derivative_one

/-- For real $\mu,C,\gamma$ and $|z|<1$, the series whose $n$-th coefficient is
$(1-\mu)\mathbf1_{n=0}+\mu\mathbf1_{n=1}+C(-1)^n\binom{\gamma}{n}$ sums at $z$ to
$1-\mu(1-z)+C(1-z)^\gamma$. This power-series identity needs no probability assumptions.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, equation (2);
generalized binomial-series form derived here. -/
theorem lamperti_binomial_series (μ C γ : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => ((if n = 0 then 1 - μ else 0) + (if n = 1 then μ else 0) +
      C * (-1) ^ n * Ring.choose γ n) * z ^ n) (1 - μ * (1 - z) + C * (1 - z) ^ γ) := by
  have he : -z ∈ Metric.eball (0 : ℝ) 1 := by simpa [eNorm_eq_nnNorm] using! hz
  have hb := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := γ)).hasSum he
  have h₀ : HasSum (fun n : ℕ => (if n = 0 then 1 - μ else 0) * z ^ n) (1 - μ) := by
    simpa using (hasSum_single (f := fun n : ℕ => (if n = 0 then 1 - μ else 0) * z ^ n) 0
      (fun n hn => by simp [hn]))
  have h₁ : HasSum (fun n : ℕ => (if n = 1 then μ else 0) * z ^ n) (μ * z) := by
    simpa using (hasSum_single (f := fun n : ℕ => (if n = 1 then μ else 0) * z ^ n) 1
      (fun n hn => by simp [hn]))
  have hb' : HasSum (fun n : ℕ => Ring.choose γ n * (-z) ^ n) ((1 - z) ^ γ) := by
    simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, sub_eq_add_neg,
      mul_comm] using hb
  convert (h₀.add h₁).add (hb'.mul_left C) using 1
  · funext n
    change _ = _ + _ + C * (Ring.choose γ n * (-z) ^ n)
    rw [show -z = (-1) * z by ring, mul_pow]
    ring
  · ring

private theorem series_at_zero (a : ℕ → ℝ)
    (hs : Summable (fun k => a k * (1 / 2 : ℝ) ^ k)) :
    HasFPowerSeriesAt (FormalMultilinearSeries.ofScalars ℝ a).sum
      (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  let A := FormalMultilinearSeries.ofScalars ℝ a
  have hr : ((1 / 2 : NNReal) : ENNReal) ≤ A.radius := by
    apply A.le_radius_of_tendsto (l := 0)
    simpa [A, FormalMultilinearSeries.ofScalars_norm, norm_mul, abs_of_nonneg] using
      hs.tendsto_atTop_zero.norm
  exact (A.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)).hasFPowerSeriesAt

/-- For an offspring probability measure with Lamperti PGF ($1<\gamma<2$, $C>0$,
$\mu-1<C<\mu/\gamma$), the mass at any natural $n$ is the sum of
$(1-\mu)\mathbf1_{n=0}+\mu\mathbf1_{n=1}$ and $C(-1)^n\binom{\gamma}{n}$.
Here the binomial coefficient uses the falling product divided by $n!$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, equation (2). -/
theorem HasLampertiPGF.mass {ν : Measure ℕ} [IsProbabilityMeasure ν] {μ C γ : ℝ}
    (h : HasLampertiPGF ν μ C γ) (n : ℕ) : ν.real {n} =
    (if n = 0 then 1 - μ else 0) + (if n = 1 then μ else 0) + C * (-1) ^ n * Ring.choose γ n := by
  let a := fun k : ℕ => ν.real {k}
  let b := fun k : ℕ => (if k = 0 then 1 - μ else 0) + (if k = 1 then μ else 0) +
    C * (-1) ^ k * Ring.choose γ k
  let A := FormalMultilinearSeries.ofScalars ℝ a
  let B := FormalMultilinearSeries.ofScalars ℝ b
  have hA := series_at_zero a (Summable.of_nonneg_of_le
    (fun k => mul_nonneg measureReal_nonneg (by positivity)) (fun k =>
      mul_le_of_le_one_left (by positivity) (show a k ≤ 1 by simp [a]))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
  have hB := series_at_zero b (lamperti_binomial_series μ C γ (z := 1 / 2) (by norm_num)).summable
  have hr : A.sum =ᶠ[𝓝[>] (0 : ℝ)] B.sum := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with z hz
    have hz' : |z| < 1 := by simpa [abs_of_pos hz.1] using hz.2
    change FormalMultilinearSeries.ofScalarsSum a z = FormalMultilinearSeries.ofScalarsSum b z
    rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
    change (∑' k, a k * z ^ k) = ∑' k, b k * z ^ k
    calc
      _ = pgf id ν z :=
        (integral_countable (integrable_pow_of_abs_le_one measurable_id hz'.le)).symm
      _ = _ := (h.pgf_eq ⟨hz.1.le, hz.2.le⟩).trans (lamperti_binomial_series μ C γ hz').tsum_eq.symm
  have he := (hA.analyticAt.frequently_eq_iff_eventually_eq hB.analyticAt).mp
    (hr.frequently.filter_mono (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx))
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℝ a b).mp
    (hA.eq_formalMultilinearSeries_of_eventually hB he)) n

/-- For a probability measure on offspring counts with Lamperti PGF ($1<\gamma<2$, $C>0$,
$\mu-1<C<\mu/\gamma$), the squared offspring count is not integrable. In particular the
second moment is not finite. The proof bounds the squared geometric difference $1-z^k$
by $k(1-z)$ before taking $z\uparrow1$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Model 2. -/
theorem HasLampertiPGF.not_integrable_sq {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {μ C γ : ℝ} (h : HasLampertiPGF ν μ C γ) : ¬ Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν := by
  intro hM
  let M := ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν
  have bound (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (k : ℕ) : 1 - z ^ k ≤ k * (1 - z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hk : z ^ k ≤ 1 := pow_le_one₀ hz.1 hz.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hz.2)]
  have main (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      C * ((1 + z) ^ γ - 2) ≤ (M - μ) * (1 - z) ^ (2 - γ) := by
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
    have hw : 0 < 1 - z := sub_pos.mpr hz.2
    have hz₂ : z ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hz'.1 hz'.2⟩
    have hzI := integrable_pow_of_abs_le_one (μ := ν) measurable_id
      (by simpa [abs_of_nonneg hz'.1] using hz'.2 : |z| ≤ 1)
    have hzI₂ := integrable_pow_of_abs_le_one (μ := ν) measurable_id
      (by simpa [abs_of_nonneg hz₂.1] using hz₂.2 : |z ^ 2| ≤ 1)
    have he (k : ℕ) : (1 - z ^ k) ^ 2 = 1 - 2 * z ^ id k + (z ^ 2) ^ id k := by
      change _ = 1 - 2 * z ^ k + (z ^ 2) ^ k
      rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
      ring
    have hsub : Integrable (fun k : ℕ => 1 - 2 * z ^ id k) ν :=
      (integrable_const (μ := ν) (1 : ℝ)).sub (hzI.const_mul 2)
    have hi := hsub.add hzI₂
    have hle := integral_mono hi (hM.mul_const ((1 - z) ^ 2)) (fun k => by
      change 1 - 2 * z ^ id k + (z ^ 2) ^ id k ≤ (k : ℝ) ^ 2 * (1 - z) ^ 2
      rw [← he, ← mul_pow]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hz'.1 hz'.2)) (bound z hz' k) 2)
    change (∫ k : ℕ, (1 - 2 * z ^ id k) + (z ^ 2) ^ id k ∂ν) ≤ _ at hle
    rw [integral_add hsub hzI₂, integral_sub (integrable_const (1 : ℝ)) (hzI.const_mul 2),
      integral_const_mul, integral_const, integral_mul_const] at hle
    change _ - 2 * pgf id ν z + pgf id ν (z ^ 2) ≤ M * (1 - z) ^ 2 at hle
    rw [h.pgf_eq hz', h.pgf_eq hz₂] at hle
    rw [show ν.real univ = 1 by simp, one_smul] at hle
    change 1 - 2 * (1 - μ * (1 - z) + C * (1 - z) ^ γ) +
      (1 - μ * (1 - z ^ 2) + C * (1 - z ^ 2) ^ γ) ≤ M * (1 - z) ^ 2 at hle
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring,
      Real.mul_rpow hw.le (by linarith [hz.1] : 0 ≤ 1 + z)] at hle
    apply (le_of_mul_le_mul_right (a := (1 - z) ^ γ) _ (Real.rpow_pos_of_pos hw γ))
    rw [mul_assoc (M - μ), Real.rpow_sub hw, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hw γ).ne',
      Real.rpow_two]
    nlinarith
  have hpow : (2 : ℝ) < 2 ^ γ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h.exponent.1
  have hz : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : 0 < 2 - γ := sub_pos.mpr h.exponent.2
  have hl := ((tendsto_const_nhds.add hz).rpow_const (p := γ)
    (Or.inl (by norm_num : (1 + 1 : ℝ) ≠ 0))).sub (tendsto_const_nhds (x := (2 : ℝ)))
  have hr : Tendsto (fun x : ℝ => (1 - x) ^ (2 - γ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    apply Filter.Tendsto.rpow_const_nhds_zero _ hpos
    simpa using (tendsto_const_nhds.sub hz : Tendsto _ _ (𝓝 ((1 : ℝ) - 1)))
  have hh := le_of_tendsto_of_tendsto (hl.const_mul C) (hr.const_mul (M - μ))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) (fun x hx => main x hx))
  norm_num at hh
  nlinarith [mul_pos h.coefficient_pos (sub_pos.mpr hpow)]

end MathlibExt.Probability
