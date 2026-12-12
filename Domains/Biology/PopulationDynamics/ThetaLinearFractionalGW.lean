/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theta-linear-fractional Galton–Watson processes

In the coordinate `(c - z) ^ (-θ)` the offspring generating function acts by
`w ↦ a * w + b`. For a regular process we relate this identity to the actual laws of the
generations, condition those laws on survival, and rescale their Laplace transforms.
-/

@[expose] public section

open MeasureTheory Filter Topology Set MathlibExt.Probability
open MathlibExt.Probability.GaltonWatson
open scoped ENNReal NNReal

namespace ThetaLinearFractionalGW

/-- The real function `c - (a * (c - z) ^ (-θ) + b) ^ ((-θ)⁻¹)`, extended at `z = c`
by `c` for positive `θ`. The power-coordinate formula concerns `z < c` and `θ ≠ 0`;
no probability interpretation is asserted outside the admissible offspring parameters.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3, equation (7). -/
noncomputable def offspring (c θ a b z : ℝ) : ℝ :=
  if z = c ∧ 0 < θ then c else c - (a * (c - z) ^ (-θ) + b) ^ (-θ)⁻¹

/-- A measure on natural offspring counts has the regular theta-linear-fractional generating
function when its PGF is `offspring 1 θ a b` everywhere on `[0,1]`. Probability normalization
is imposed separately on the measure in the probabilistic results.
Sources: Grosjean and Huillet, arXiv:1607.01915, §§2.1 and 3, equation (7). -/
def HasOffspringPGF (ν : Measure ℕ) (θ a b : ℝ) : Prop :=
  EqOn (pgf id ν) (offspring 1 θ a b) (Icc 0 1)

private theorem gap {c θ a b z : ℝ} (hz : z < c) :
    c - offspring c θ a b z = (a * (c - z) ^ (-θ) + b) ^ (-θ)⁻¹ := by
  simp [offspring, hz.ne]

private theorem gap_pos {c θ a b z : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hz : z < c) :
    0 < c - offspring c θ a b z := by
  rw [gap hz]
  exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg
    (mul_pos ha (Real.rpow_pos_of_pos (sub_pos.mpr hz) _)) hb) _

private theorem coord {c θ a b z : ℝ} (ht : θ ≠ 0) (ha : 0 < a) (hb : 0 ≤ b) (hz : z < c) :
    (c - offspring c θ a b z) ^ (-θ) = a * (c - z) ^ (-θ) + b := by
  rw [gap hz, Real.rpow_inv_rpow _ (neg_ne_zero.mpr ht)]
  exact add_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (sub_nonneg.mpr hz.le) _)) hb

private theorem iter_lt {c θ a b z : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) (hz : z < c) :
    (offspring c θ a b)^[n] z < c := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact sub_pos.mp (gap_pos ha hb ih)

/-- In the coordinate `(c - z) ^ (-θ)`, generation `n` has slope `a ^ n` and intercept
`b * ∑ j < n, a ^ j` for `θ ≠ 0`, `a > 0`, `b ≥ 0`, and `z < c`. This is an identity of
real maps and does not need admissibility of the parameters as an offspring law.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2, equation (10). -/
theorem iterate_coordinate {c θ a b z : ℝ} (ht : θ ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (n : ℕ) (hz : z < c) :
    (c - (offspring c θ a b)^[n] z) ^ (-θ) =
      a ^ n * (c - z) ^ (-θ) + b * ∑ i ∈ Finset.range n, a ^ i := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (sub_pos.mp (gap_pos ha hb hz)), coord ht ha hb hz,
      Finset.sum_range_succ, pow_succ]
    ring

/-- For `θ ≠ 0`, `a > 0`, `a ≠ 1`, `b ≥ 0` and `z < c`, the `n`-th iterate is
`c - (a ^ n * (c-z) ^ (-θ) + b * ((a ^ n - 1)/(a-1))) ^ ((-θ)⁻¹)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2, equation (10). -/
theorem iterate_offspring {c θ a b z : ℝ} (ht : θ ≠ 0) (ha : 0 < a) (ha' : a ≠ 1)
    (hb : 0 ≤ b) (n : ℕ) (hz : z < c) :
    (offspring c θ a b)^[n] z = c -
      (a ^ n * (c - z) ^ (-θ) + b * ((a ^ n - 1) / (a - 1))) ^ (-θ)⁻¹ := by
  rw [← geom_sum_eq ha' n, ← iterate_coordinate ht ha hb n hz,
    Real.rpow_rpow_inv (sub_nonneg.mpr (iter_lt ha hb n hz).le) (neg_ne_zero.mpr ht)]
  ring

/-- For `θ ≠ 0`, `b ≥ 0`, `z < c` and `a = 1`, the `n`-th iterate is
`c - ((c - z) ^ (-θ) + n * b) ^ ((-θ)⁻¹)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2, equation (10), and Proposition 6. -/
theorem iterate_offspring_one {c θ b z : ℝ} (ht : θ ≠ 0) (hb : 0 ≤ b) (n : ℕ) (hz : z < c) :
    (offspring c θ 1 b)^[n] z = c - ((c - z) ^ (-θ) + n * b) ^ (-θ)⁻¹ := by
  have h := iterate_coordinate ht (a := 1) one_pos hb n hz
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [mul_comm (n : ℝ) b, ← h,
    Real.rpow_rpow_inv (sub_nonneg.mpr (iter_lt one_pos hb n hz).le) (neg_ne_zero.mpr ht)]
  ring

/-- For a probability offspring law `ν` with PGF `offspring 1 θ a b` on `[0,1]`, its
one-founder's generation-`n` PGF at any `z ∈ [0,1]` is the `n`-fold iterate of this map.
Sources: Grosjean and Huillet, arXiv:1607.01915, §2.1, equation (1), and §3. -/
theorem pgf_generation {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b z : ℝ}
    (h : HasOffspringPGF ν θ a b) (n : ℕ) (hz : z ∈ Icc 0 1) :
    pgf id (law ν n) z = (offspring 1 θ a b)^[n] z := by
  rw [pgf_law ν n hz]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      h (iterate_pgf_mem_Icc ν n hz), ih]

private theorem extinction_at {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b : ℝ}
    (h : HasOffspringPGF ν θ a b) (n : ℕ) :
    (law ν n).real {0} = (offspring 1 θ a b)^[n] 0 := by
  calc (law ν n).real {0} = pgf id (law ν n) 0 := by
         rw [pgf_zero id _ measurable_id]
         exact congrArg _ (Set.ext fun k => by simp)
       _ = _ := pgf_generation h n (by simp)

/-- For a probability offspring law with PGF `offspring 1 θ 1 b` on `[0,1]`, `θ > 0`
and `b ≥ 0`, the probability of survival from one founder through generation `n` is
`(1 + n * b) ^ (-1/θ)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 6. -/
theorem critical_survival {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ b : ℝ}
    (h : HasOffspringPGF ν θ 1 b) (ht : 0 < θ) (hb : 0 ≤ b) (n : ℕ) :
    1 - (law ν n).real {0} = (1 + n * b) ^ (-θ)⁻¹ := by
  rw [extinction_at h, iterate_offspring_one ht.ne' hb n zero_lt_one]
  simp

private theorem critical_decay {θ b : ℝ} (ht : 0 < θ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (1 + n * b) ^ (-θ)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + (n : ℝ) * b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (inv_pos.mpr ht)).comp h

/-- For a probability offspring law with PGF `offspring 1 θ 1 b` on `[0,1]`, `θ > 0`
and `b > 0`, the eventual extinction probability from one founder is one.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 6. -/
theorem critical_extinction {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ b : ℝ}
    (h : HasOffspringPGF ν θ 1 b) (ht : 0 < θ) (hb : 0 < b) : extinctionProb ν = 1 := by
  have he := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_law_real_zero ν)
  simp_rw [critical_survival h ht hb.le] at he
  linarith [tendsto_nhds_unique he (critical_decay ht hb)]

private theorem coeff_limit {a b : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun n : ℕ => b * ((a ^ n - 1) / (a - 1))) atTop (𝓝 (b / (1 - a))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'
  have he : b / (1 - a) = b * ((0 - 1) / (a - 1)) := by
    field_simp [sub_ne_zero.mpr ha'.ne, sub_ne_zero.mpr ha'.ne']
    ring
  rw [he]
  exact (tendsto_const_nhds (x := b)).mul
    ((hp.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const (a - 1))

/-- For a probability offspring law with PGF `offspring 1 θ a b` on `[0,1]`, `θ > 0`,
`0 < a < 1`, and `b > 0`, extinction from one founder has probability
`1 - (b/(1-a)) ^ (-1/θ)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2, case (C), and Proposition 7. -/
theorem supercritical_extinction {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    extinctionProb ν = 1 - (b / (1 - a)) ^ (-θ)⁻¹ := by
  apply tendsto_nhds_unique (tendsto_law_real_zero ν)
  have hpos := div_pos hb (sub_pos.mpr ha')
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').add
    (coeff_limit (b := b) ha ha')
  rw [zero_add] at htend
  apply (tendsto_const_nhds.sub (htend.rpow_const (.inl hpos.ne'))).congr
  intro n
  rw [extinction_at h, iterate_offspring ht.ne' ha ha'.ne hb.le n zero_lt_one]
  simp

private theorem gap_regular {θ x A B : ℝ} (ht : θ ≠ 0) (hx : 0 < x) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A * x ^ (-θ) + B) ^ (-θ)⁻¹ = x * (A + B * x ^ θ) ^ (-θ)⁻¹ := by
  have hp := Real.rpow_pos_of_pos hx θ
  have e : A * x ^ (-θ) + B = x ^ (-θ) * (A + B * x ^ θ) := by
    rw [Real.rpow_neg hx.le]
    field_simp
  rw [e, Real.mul_rpow (Real.rpow_nonneg hx.le _) (by positivity),
    Real.rpow_rpow_inv hx.le (neg_ne_zero.mpr ht)]

/-- For a probability offspring law with PGF `offspring 1 θ a b` on `[0,1]`, `θ > 0`,
`a > 1` and `b > 0`, the PGF conditioned on survival converges at each `0 ≤ z ≤ 1` to
`1 - (1-z) * (α + β*(1-z)^θ)^(-1/θ)`, `α=(a-1)/(a+b-1)`, `β=b/(a+b-1)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 2, equation (13). -/
theorem yaglom_pgf {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b z : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ha : 1 < a) (hb : 0 < b)
    (hz : z ∈ Icc 0 1) :
    Tendsto (fun n => pgf id (ProbabilityTheory.cond (law ν n) ({0} : Set ℕ)ᶜ) z)
      atTop (𝓝 (1 - (1 - z) * ((a - 1) / (a + b - 1) +
        b / (a + b - 1) * (1 - z) ^ θ) ^ (-θ)⁻¹)) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let w := (1 - z) ^ (-θ)
  let C := b / (a - 1)
  have hC : 0 < C := div_pos hb (sub_pos.mpr ha)
  have hd : 0 < a + b - 1 := by linarith
  have hsurv (n : ℕ) : 0 < 1 - (law ν n).real {0} := by
    rw [extinction_at h]; exact sub_pos.mpr (iter_lt ha0 hb.le n zero_lt_one)
  have hmass (n : ℕ) : (law ν n).real ({0} : Set ℕ)ᶜ = 1 - (law ν n).real {0} := by
    simp [measureReal_compl (measurableSet_singleton 0)]
  rcases hz.2.eq_or_lt with rfl | hz'
  · have hi (n : ℕ) := ProbabilityTheory.cond_isProbabilityMeasure (μ := law ν n)
      (s := ({0} : Set ℕ)ᶜ) (by
        intro e
        have hh : (law ν n).real ({0} : Set ℕ)ᶜ = 0 := by simp [measureReal_def, e]
        linarith [hmass n, hsurv n])
    simp [pgf_one]
  have hw : 0 < w := Real.rpow_pos_of_pos (sub_pos.mpr hz') _
  let D (n : ℕ) := C * (1 - a⁻¹ ^ n)
  have hD (n : ℕ) : 0 ≤ D n := mul_nonneg hC.le (sub_nonneg.mpr
    (pow_le_one₀ (inv_nonneg.mpr ha0.le) (inv_le_one_of_one_le₀ ha.le)))
  have hDt : Tendsto D atTop (𝓝 C) := by
    have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha0.le)
      (inv_lt_one_of_one_lt₀ ha)
    simpa [D] using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hv)
  have hratio := ((tendsto_const_nhds (x := w)).add hDt).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hDt) (by linarith : 1 + C ≠ 0)
  have hresult := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hratio.rpow_const (p := (-θ)⁻¹) (.inl (div_pos (by linarith) (by linarith)).ne'))
  have hnorm : (w + C) / (1 + C) = (a - 1) / (a + b - 1) * w + b / (a + b - 1) := by
    dsimp [C]; field_simp [sub_ne_zero.mpr ha.ne']; ring
  rw [hnorm, gap_regular ht.ne' (sub_pos.mpr hz') (div_nonneg (sub_nonneg.mpr ha.le) hd.le)
    (div_nonneg hb.le hd.le)] at hresult
  apply hresult.congr
  intro n
  have hi : Integrable (fun k : ℕ => z ^ k) (law ν n) :=
    integrable_pow_of_abs_le_one (X := id) measurable_id (by simpa [abs_of_nonneg hz.1] using hz.2)
  have hr := integral_add_compl (measurableSet_singleton (0 : ℕ)) hi
  rw [integral_singleton] at hr
  simp only [pow_zero, smul_eq_mul, mul_one] at hr
  have hcond : pgf id (ProbabilityTheory.cond (law ν n) ({0} : Set ℕ)ᶜ) z =
      1 - (1 - pgf id (law ν n) z) / (1 - (law ν n).real {0}) := by
    simp only [pgf, id_eq, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, ← measureReal_def, hmass]
    field_simp [(hsurv n).ne']; linarith
  rw [hcond, pgf_generation h n hz, extinction_at h,
    iterate_offspring ht.ne' ha0 ha.ne' hb.le n hz',
    iterate_offspring ht.ne' ha0 ha.ne' hb.le n zero_lt_one]
  simp only [sub_sub_cancel, sub_zero, Real.one_rpow, mul_one]
  have hc : b * ((a ^ n - 1) / (a - 1)) = a ^ n * D n := by
    dsimp [D, C]; rw [inv_pow]; field_simp [ha0.ne', sub_ne_zero.mpr ha.ne']
  have h₁ : 0 ≤ a ^ n * ((1 - z) ^ (-θ) + D n) :=
    mul_nonneg (pow_nonneg ha0.le n) (add_nonneg hw.le (hD n))
  have h₂ : 0 ≤ a ^ n * (1 + D n) := mul_nonneg (pow_nonneg ha0.le n) (by linarith [hD n])
  rw [hc, ← mul_add, ← mul_one_add, ← Real.div_rpow h₁ h₂,
    mul_div_mul_left _ _ (pow_ne_zero _ ha0.ne')]
  rfl

/-- The function `1 - λ * (1 + C * λ^θ)^(-1/θ)` on real arguments, using totalized real
powers. For the mean-one supercritical normalization the parameter is `C = b/(1-a)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2 (10) and §4.1 (17)–(18);
normalization for `μ⁻ⁿ Nₙ` derived here from (10). -/
noncomputable def limitLaplace (θ C t : ℝ) : ℝ := 1 - t * (1 + C * t ^ θ) ^ (-θ)⁻¹

private theorem laplace_gap {θ C t : ℝ} (ht : θ ≠ 0) (hC : 0 ≤ C) (hu : 0 < t) :
    1 - limitLaplace θ C t = (t ^ (-θ) + C) ^ (-θ)⁻¹ := by
  simpa [limitLaplace] using (gap_regular ht hu (A := 1) zero_le_one hC).symm

private theorem exp_scale {r t : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => (1 - Real.exp (-t * r ^ n)) / r ^ n) atTop (𝓝 t) := by
  have hder : HasDerivAt (fun x : ℝ => 1 - Real.exp (-t * x)) t 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (-t)).exp.const_sub 1) using 1 <;> simp
  have hp : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr',
      .of_forall fun n => pow_pos hr n⟩
  simpa [Function.comp_def, div_eq_inv_mul, smul_eq_mul] using
    hder.tendsto_slope_zero_right.comp hp

/-- For a probability offspring law with PGF `offspring 1 θ a b` on `[0,1]`, `θ > 0`,
`0 < a < 1`, `b > 0`, and `λ ≥ 0`, the Laplace transform of the generation size rescaled
by `(a^(1/θ))^n` tends to `1 - λ * (1 + b/(1-a) * λ^θ)^(-1/θ)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2 (10) and Proposition 7;
the scale for `μ⁻ⁿ Nₙ` is derived here rather than using the scale printed in (18). -/
theorem tendsto_rescaled_laplace {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b t : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hu : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ k : ℕ, Real.exp ((-t * (a ^ θ⁻¹) ^ n) * k) ∂law ν n)
      atTop (𝓝 (limitLaplace θ (b / (1 - a)) t)) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [limitLaplace]
  let r := a ^ θ⁻¹
  let C := b / (1 - a)
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have hC : 0 < C := div_pos hb (sub_pos.mpr ha')
  have hsmall := exp_scale (t := t) hr (Real.rpow_lt_one ha.le ha' (inv_pos.mpr ht))
  have hcoord := (hsmall.rpow_const (p := -θ) (.inl hu.ne')).add (coeff_limit (b := b) ha ha')
  have hend := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hcoord.rpow_const (p := (-θ)⁻¹) (.inl (add_pos (Real.rpow_pos_of_pos hu _) hC).ne'))
  rw [← laplace_gap ht.ne' hC.le hu, sub_sub_cancel] at hend
  apply hend.congr
  intro n
  let z := Real.exp (-t * r ^ n)
  have hz : z < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hu)
    (pow_pos hr n))
  have hz0 : 0 < z := Real.exp_pos _
  have he : (∫ k : ℕ, Real.exp ((-t * r ^ n) * k) ∂law ν n) = pgf id (law ν n) z := by
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    change Real.exp ((-t * r ^ n) * (k : ℝ)) = (Real.exp (-t * r ^ n)) ^ k
    rw [mul_comm (-t * r ^ n), Real.exp_nat_mul]
  rw [he, pgf_generation h n ⟨hz0.le, hz.le⟩, iterate_offspring ht.ne' ha ha'.ne hb.le n hz]
  have hp : (r ^ n) ^ (-θ) = (a ^ n)⁻¹ := by
    rw [Real.rpow_neg (pow_pos hr n).le, ← Real.rpow_pow_comm hr.le,
      Real.rpow_inv_rpow ha.le ht.ne']
  change 1 - (((1 - z) / r ^ n) ^ (-θ) + _) ^ (-θ)⁻¹ = _
  rw [Real.div_rpow (sub_pos.mpr hz).le (pow_pos hr n).le, hp, div_inv_eq_mul,
    mul_comm (a ^ n)]

/-- For the logarithmic limiting model `z ↦ c - (c-ρ)*((c-z)/(c-ρ))^a`, with `ρ < c`
and `z < c`, the `n`-th iterate replaces `a` by `a^n`. This identity is algebraic and
applies to every real `a`; admissibility as a PGF is not asserted.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2, equation (11); iteration derived here. -/
theorem iterate_logarithmic {c ρ z : ℝ} (a : ℝ) (hρ : ρ < c) (hz : z < c) (n : ℕ) :
    (fun u : ℝ => c - (c - ρ) * ((c - u) / (c - ρ)) ^ a)^[n] z =
      c - (c - ρ) * ((c - z) / (c - ρ)) ^ (a ^ n) := by
  have hk := sub_pos.mpr hρ
  have hx := div_pos (sub_pos.mpr hz) hk
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, Real.rpow_one]
    field_simp [hk.ne']
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sub_sub_cancel, mul_div_cancel_left₀ _ hk.ne',
      ← Real.rpow_mul hx.le, pow_succ]

/-- For a probability offspring law with PGF `offspring 1 θ a b` on `[0,1]`, `θ > 0`,
`a > 1` and `b ≥ 0`, the eventual extinction probability from one founder is one.
Sources: Grosjean and Huillet, arXiv:1607.01915, §§2.1 and 3.2, case (A)(i). -/
theorem subcritical_extinction {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ha : 1 < a) (hb : 0 ≤ b) :
    extinctionProb ν = 1 := by
  have ha0 := zero_lt_one.trans ha
  have htop : Tendsto (fun n : ℕ => a ^ n + b * ((a ^ n - 1) / (a - 1))) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt ha)
    intro n
    exact le_add_of_nonneg_right (mul_nonneg hb (div_nonneg
      (sub_nonneg.mpr (one_le_pow₀ ha.le)) (sub_nonneg.mpr ha.le)))
  have hd := (tendsto_rpow_neg_atTop (inv_pos.mpr ht)).comp htop
  apply tendsto_nhds_unique (tendsto_law_real_zero ν)
  have hv := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  rw [sub_zero] at hv
  apply hv.congr
  intro n
  rw [extinction_at h, iterate_offspring ht.ne' ha0 ha.ne' hb n zero_lt_one]
  simp

/-- For a measure `ν` on `ℕ`, the real mass at zero of the `i`-fold convolution of `law ν n`
is the `i`-th power of its one-copy mass, including `i = 0` (mass one). For probability
offspring laws this is extinction by generation `n` from `i` independent founders. Outside
that setting `Measure.real` reads infinite mass as zero.
Sources: Grosjean and Huillet, arXiv:1607.01915, §2.1, equation (2) at zero;
the extension from probability laws to measures is derived here. -/
theorem founders_extinction_at (ν : Measure ℕ) (n i : ℕ) :
    (Measure.convPow (law ν n) i).real {0} = (law ν n).real {0} ^ i := by
  induction i with
  | zero => simp [Measure.convPow_zero, measureReal_def]
  | succ i ih =>
    have pre : (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {0} = ({0} : Set ℕ) ×ˢ {0} := by
      ext ⟨x, y⟩
      exact Nat.add_eq_zero_iff
    rw [Measure.convPow_succ, pow_succ, ← ih]
    simp only [measureReal_def, Measure.conv, Measure.map_apply measurable_add
      (measurableSet_singleton 0), pre, Measure.prod_prod, ENNReal.toReal_mul]

/-- For a probability offspring law with PGF `offspring 1 θ 1 b` on `[0,1]`, `θ > 0`,
`b > 0`, and `i` independent founders, the survival probability under their generation-`n`
convolution law, divided by `(nb)^(-1/θ)`, tends to `i`. With no founders survival is zero.
Sources: Grosjean and Huillet, arXiv:1607.01915, §2.1 (2) and §4.1, Proposition 6. -/
theorem critical_survival_founders {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ b : ℝ}
    (h : HasOffspringPGF ν θ 1 b) (ht : 0 < θ) (hb : 0 < b) (i : ℕ) :
    Tendsto (fun n : ℕ =>
      (1 - (Measure.convPow (law ν n) i).real {0}) / ((n : ℝ) * b) ^ (-θ)⁻¹)
      atTop (𝓝 (i : ℝ)) := by
  simp_rw [founders_extinction_at]
  have hq := tendsto_law_real_zero ν
  rw [critical_extinction h ht hb] at hq
  have hg : Tendsto (fun n => ∑ j ∈ Finset.range i, (law ν n).real {0} ^ j) atTop (𝓝 (i : ℝ)) := by
    simpa using (show Tendsto (fun n => ∑ j ∈ Finset.range i, (law ν n).real {0} ^ j) atTop
      (𝓝 (∑ j ∈ Finset.range i, (1 : ℝ) ^ j)) from tendsto_finsetSum _ fun j _ => hq.pow j)
  have hv : Tendsto (fun n : ℕ => ((n : ℝ) * b)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hb)).add
      (tendsto_const_nhds (x := (1 : ℝ))))
  have H := hg.mul (hv.rpow_const (p := (-θ)⁻¹) (.inl one_ne_zero))
  rw [Real.one_rpow, mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) * b := mul_pos (Nat.cast_pos.mpr hn) hb
  rw [← geom_sum_mul_neg ((law ν n).real {0}) i, critical_survival h ht hb.le, mul_div_assoc,
    ← Real.div_rpow (by linarith) hp.le, add_div, div_self hp.ne', one_div]

/-- For `θ > 0`, `a > 1`, `b > 0` and `z ≤ 1`, set `α=(a-1)/(a+b-1)` and
`β=b/(a+b-1)`. The real function `F=offspring 1 θ α β` satisfies Schröder's equation
`1-F(offspring 1 θ a b z) = a^(-1/θ) * (1-F(z))`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1 (12)–(13), Proposition 2. -/
theorem yaglom_schroeder {θ a b z : ℝ} (ht : 0 < θ) (ha : 1 < a) (hb : 0 < b) (hz : z ≤ 1) :
    let F := offspring 1 θ ((a - 1) / (a + b - 1)) (b / (a + b - 1))
    1 - F (offspring 1 θ a b z) = a ^ (-θ)⁻¹ * (1 - F z) := by
  dsimp only
  rcases hz.eq_or_lt with rfl | hz
  · simp [offspring, ht]
  have ha0 := zero_lt_one.trans ha
  have hD : 0 < a + b - 1 := by linarith
  have hw : 0 < (1-z) ^ (-θ) := Real.rpow_pos_of_pos (sub_pos.mpr hz) _
  rw [gap (sub_pos.mp (gap_pos ha0 hb.le hz)), coord ht.ne' ha0 hb.le hz, gap hz,
    ← Real.mul_rpow ha0.le (add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) hD.le)
      hw.le) (div_nonneg hb.le hD.le))]
  congr 1
  field_simp
  ring

/-- For `θ > 0`, `0 < a < 1`, `b > 0`, and `t ≥ 0`, the real function `L=limitLaplace θ (b/(1-a))`
satisfies Poincaré's equation `L(a^(-1/θ)*t) = offspring 1 θ a b (L t)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, equation (17). -/
theorem laplace_poincare {θ a b t : ℝ} (ht : 0 < θ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (hu : 0 ≤ t) :
    let L := limitLaplace θ (b / (1 - a))
    L (a ^ (-θ)⁻¹ * t) = offspring 1 θ a b (L t) := by
  dsimp only
  rcases hu.eq_or_lt with rfl | hu
  · simp [limitLaplace, offspring, ht]
  let C := b / (1 - a)
  have hC : 0 < C := div_pos hb (sub_pos.mpr ha')
  have hbase : 0 < t ^ (-θ) + C := add_pos (Real.rpow_pos_of_pos hu _) hC
  have he := laplace_gap ht.ne' hC.le hu
  have hlt : limitLaplace θ C t < 1 := sub_pos.mp (he.symm ▸ Real.rpow_pos_of_pos hbase _)
  suffices e : 1 - limitLaplace θ C (a ^ (-θ)⁻¹ * t) = 1 - offspring 1 θ a b (limitLaplace θ C t) by
    linarith only [e]
  rw [laplace_gap ht.ne' hC.le (mul_pos (Real.rpow_pos_of_pos ha _) hu), gap hlt, he,
    Real.rpow_inv_rpow hbase.le (neg_ne_zero.mpr ht.ne'),
    Real.mul_rpow (Real.rpow_pos_of_pos ha _).le hu.le,
    Real.rpow_inv_rpow ha.le (neg_ne_zero.mpr ht.ne')]
  congr 1
  dsimp [C]
  field_simp [sub_ne_zero.mpr ha'.ne']
  ring

/-- For a probability offspring law with `offspring 1 θ a b` as PGF on `[0,1]`, `θ > 0`,
`a > 0` and `b ≥ 0`, its mean offspring count is finite and equals `a^(-1/θ)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §3.2, cases (A)(i), (B) and (C). -/
theorem offspring_mean {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ha : 0 < a) (hb : 0 ≤ b) :
    mean ν = ENNReal.ofReal (a ^ (-θ)⁻¹) := by
  let u (n : ℕ) := (1 / 2 : ℝ) ^ n
  let s (n : ℕ) := 1 - u n
  have hu (n : ℕ) : 0 < u n := pow_pos (by norm_num) n
  have hs (n : ℕ) : s n ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)),
      sub_lt_self _ (hu n)⟩
  have hum : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [s, u]
    rw [pow_succ]
    linarith [hu n]
  have hut : Tendsto u atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hst : Tendsto s atTop (𝓝 1) := by simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).sub hut
  let G (n k : ℕ) := ∑ j ∈ Finset.range k, s n ^ j
  have hlim : Tendsto (fun n => ∫⁻ k, ENNReal.ofReal (G n k) ∂ν) atTop (𝓝 (mean ν)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone (fun _ => measurable_from_nat.aemeasurable)
    · exact .of_forall fun k i j hij => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun _ _ =>
        pow_le_pow_left₀ (hs i).1 (hum hij) _)
    · refine .of_forall fun k => ?_
      have hk : Tendsto (fun n => G n k) atTop (𝓝 (k : ℝ)) := by
        simpa [G] using (show Tendsto (fun n => ∑ j ∈ Finset.range k, s n ^ j) atTop
          (𝓝 (∑ j ∈ Finset.range k, (1 : ℝ) ^ j)) from tendsto_finsetSum _ fun j _ => hst.pow j)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (k : ℝ)).comp hk
  have he (n : ℕ) : (∫⁻ k, ENNReal.ofReal (G n k) ∂ν) =
      ENNReal.ofReal ((a + b * u n ^ θ) ^ (-θ)⁻¹) := by
    have hd : 1 - s n = u n := sub_sub_cancel _ _
    have hg (k : ℕ) : G n k = (1 - s n ^ k) / u n := by
      rw [eq_div_iff (hu n).ne', ← hd]; exact geom_sum_mul_neg _ _
    have hi : Integrable (fun k : ℕ => s n ^ k) ν := integrable_pow_of_abs_le_one (X := id)
      measurable_id (by simpa [abs_of_nonneg (hs n).1] using (hs n).2.le)
    have hi' : Integrable (G n) ν := by
      simp_rw [funext (hg ·)]
      exact ((integrable_const (1 : ℝ)).sub hi).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun k =>
      Finset.sum_nonneg fun j _ => pow_nonneg (hs n).1 j)]
    simp_rw [funext (hg ·)]
    rw [integral_div, integral_sub (integrable_const 1) hi, integral_const, probReal_univ,
      one_smul]
    change ENNReal.ofReal ((1 - pgf id ν (s n)) / u n) = _
    rw [h ⟨(hs n).1, (hs n).2.le⟩, gap (hs n).2, hd,
      gap_regular ht.ne' (hu n) ha.le hb, mul_div_cancel_left₀ _ (hu n).ne']
  have huθ := hut.rpow_const (p := θ) (.inr ht.le)
  rw [Real.zero_rpow ht.ne'] at huθ
  have hA := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).mul huθ)
  rw [mul_zero, add_zero] at hA
  simp_rw [he] at hlim
  exact tendsto_nhds_unique hlim (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hA.rpow_const (.inl ha.ne')))

/-- For `θ > 0` and `C > 0`, the real function `limitLaplace θ C` tends to `1-C^(-1/θ)`
as its argument tends to positive infinity.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 7. -/
theorem laplace_atTop {θ C : ℝ} (ht : 0 < θ) (hC : 0 < C) :
    Tendsto (limitLaplace θ C) atTop (𝓝 (1 - C ^ (-θ)⁻¹)) := by
  have h := (tendsto_rpow_neg_atTop ht).add (tendsto_const_nhds (x := C))
  rw [zero_add] at h
  apply ((tendsto_const_nhds (x := (1 : ℝ))).sub (h.rpow_const (.inl hC.ne'))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hu
  linarith only [laplace_gap ht.ne' hC.le hu]

/-- For `θ > 0` and real `C`, the negative right difference quotient `(1-L(t))/t` of
`L=limitLaplace θ C` tends to one as `t` decreases to zero. Since `L(0)=1`, its right slope
at zero is `-1`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1 (17)–(18); mean-one scale derived here. -/
theorem laplace_unit_slope {θ : ℝ} (ht : 0 < θ) (C : ℝ) :
    Tendsto (fun t => (1 - limitLaplace θ C t) / t) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun x : ℝ => x ^ θ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ht.ne'] using
      ((Real.continuous_rpow_const ht.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := C)).mul hu)
  rw [mul_zero, add_zero] at h
  have hh := h.rpow_const (p := (-θ)⁻¹) (.inl one_ne_zero)
  rw [Real.one_rpow] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  simp [limitLaplace, (show 0 < t from ht').ne']

/-- For `θ > 0`, `C > 0`, and a probability law `Q` on the reals concentrated on
nonnegative values, if its Laplace transform is `limitLaplace θ C` for `t ≥ 0`, then
its mass at zero is `Q{0} = 1-C^(-1/θ)`. This mass is zero at `C=1` and positive for `C>1`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 7. -/
theorem atom_of_laplace {Q : Measure ℝ} [IsProbabilityMeasure Q] {θ C : ℝ}
    (ht : 0 < θ) (hC : 0 < C) (hs : ∀ᵐ x ∂Q, 0 ≤ x)
    (hL : ∀ t : ℝ, 0 ≤ t → (∫ x, Real.exp (-t * x) ∂Q) = limitLaplace θ C t) :
    Q.real {0} = 1 - C ^ (-θ)⁻¹ := by
  have hlim : Tendsto (fun n : ℕ => ∫ x, Real.exp (-(n : ℝ) * x) ∂Q) atTop (𝓝 (Q.real {0})) := by
    rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n; fun_prop
    · exact integrable_const 1
    · intro n
      filter_upwards [hs] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hx)
    · filter_upwards [hs] with x hx
      rcases hx.eq_or_lt with rfl | hx
      · simp
      · simp only [Set.indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx.ne')]
        simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx))
  simp_rw [hL _ (Nat.cast_nonneg _)] at hlim
  exact tendsto_nhds_unique hlim ((laplace_atTop ht hC).comp tendsto_natCast_atTop_atTop)

/-- When `θ = 1`, `C > 0`, and `t ≥ 0`, the value of the real function `limitLaplace 1 C` at `t`
is `1 - 1/C + (1/C)/(1+C*t)`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Corollary 8, rescaled as in (10). -/
theorem laplace_one {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t) :
    limitLaplace 1 C t = 1 - 1 / C + (1 / C) / (1 + C * t) := by
  have hd : 0 < 1 + C * t := by positivity
  simp only [limitLaplace, Real.rpow_one, inv_neg, inv_one, Real.rpow_neg_one]
  field_simp
  ring

private noncomputable def expTest (t : ℝ) (ht : 0 ≤ t) : BoundedContinuousFunction ℝ≥0 ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.exp (-t * (x : ℝ)), by fun_prop⟩ 1 (by
    intro x y
    have h₁ (v : ℝ≥0) : Real.exp (-t * (v : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) v.2)
    change dist (Real.exp _) (Real.exp _) ≤ _
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [h₁ x, h₁ y,
      Real.exp_pos (-t * (x : ℝ)), Real.exp_pos (-t * (y : ℝ))])

private theorem laplace_determines {P Q : ProbabilityMeasure ℝ≥0}
    (h : ∀ n : ℕ, (∫ x, expTest n (Nat.cast_nonneg n) x ∂P) =
      ∫ x, expTest n (Nat.cast_nonneg n) x ∂Q) : P = Q := by
  let f (x : ℝ≥0) := Real.exp (-(x : ℝ))
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hem := hm.measurableEmbedding (show Function.Injective f from fun x y e =>
    Subtype.ext (neg_injective (Real.exp_injective e)))
  have hzero (R : ProbabilityMeasure ℝ≥0) : (R.map f : Measure ℝ) (Icc 0 1)ᶜ = 0 := by
    rw [ProbabilityMeasure.map_apply' _ hm.aemeasurable measurableSet_Icc.compl]
    have hpre : f ⁻¹' (Icc 0 1)ᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hx ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr x.2)⟩
    rw [hpre, measure_empty]
  apply Subtype.ext
  apply hem.map_injective
  apply ext_of_forall_integral_pow_eq_of_compl_Icc (hzero P) (hzero Q)
  intro k
  have e (R : ProbabilityMeasure ℝ≥0) : (∫ x : ℝ, x ^ k ∂(R : Measure ℝ≥0).map f) =
      ∫ x, expTest k (Nat.cast_nonneg k) x ∂R := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change Real.exp (-(x : ℝ)) ^ k = Real.exp (-(k : ℝ) * (x : ℝ))
    rw [← Real.exp_nat_mul, mul_neg, neg_mul]
  exact (e P).trans ((h k).trans (e Q).symm)

private theorem tight_mean_one (P : ℕ → ProbabilityMeasure ℝ≥0)
    (hP : ∀ n, (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂P n) = 1) :
    IsTightMeasureSet {((μ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) | μ ∈ range P} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨N, hN, hsmall⟩ := ((eventually_gt_atTop 0).and
    (ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds hε))).exists
  refine ⟨Icc 0 (N : ℝ≥0), isCompact_Icc, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hmark := meas_ge_le_lintegral_div (μ := (P n : Measure ℝ≥0))
    (f := fun x : ℝ≥0 => (x : ℝ≥0∞)) (by fun_prop) (ε := (N : ℝ≥0∞))
    (Nat.cast_ne_zero.mpr hN.ne') (by simp)
  rw [hP, one_div] at hmark
  refine le_trans (measure_mono ?_) (hmark.trans hsmall.le)
  intro x hx
  have hh : (N : ℝ≥0) < x := lt_of_not_ge fun he => hx ⟨zero_le, he⟩
  exact_mod_cast hh.le

/-- For a probability offspring law with PGF `offspring 1 θ a b` on `[0,1]`, `θ > 0`,
`0 < a < 1` and `b > 0`, the laws of `(a^(1/θ))^n Nₙ` on the nonnegative half-line converge
weakly to a probability law. Its Laplace transform at each `t ≥ 0` is
`1 - t*(1 + b/(1-a)*t^θ)^(-1/θ)`. The proof uses tightness and moment determinacy on `[0,1]`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 7;
the normalization is derived from equation (10). -/
theorem supercritical_limit {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    let r : ℝ≥0 := ⟨a ^ θ⁻¹, (Real.rpow_pos_of_pos ha _).le⟩
    let P (n : ℕ) : ProbabilityMeasure ℝ≥0 := ProbabilityMeasure.map
      ⟨law ν n, inferInstance⟩ (fun k : ℕ => r ^ n * k)
    ∃ Q : ProbabilityMeasure ℝ≥0, Tendsto P atTop (𝓝 Q) ∧
      ∀ t : ℝ, 0 ≤ t → (∫ x : ℝ≥0, Real.exp (-t * x) ∂Q) = limitLaplace θ (b / (1 - a)) t := by
  intro r P
  let C := b / (1 - a)
  have hr : 0 < (r : ℝ) := Real.rpow_pos_of_pos ha _
  have hrm : (r : ℝ) * a ^ (-θ)⁻¹ = 1 := by
    change a ^ θ⁻¹ * a ^ (-θ)⁻¹ = 1
    rw [inv_neg, Real.rpow_neg ha.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha θ⁻¹).ne']
  have hm (n : ℕ) : (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂P n) = 1 := by
    change (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(law ν n).map (fun k : ℕ => r ^ n * k)) = 1
    rw [lintegral_map (by fun_prop) measurable_from_nat]
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast]
    rw [lintegral_const_mul _ measurable_from_nat, lintegral_law, offspring_mean h ht ha hb.le,
      ← mul_pow]
    have he : (r : ℝ≥0∞) * ENNReal.ofReal (a ^ (-θ)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hr.le, hrm, ENNReal.ofReal_one]
    rw [he, one_pow]
  have hc : IsCompact (closure (range P)) :=
    isCompact_closure_of_isTightMeasureSet (tight_mean_one P hm)
  have hs (n : ℕ) : P n ∈ closure (range P) := subset_closure ⟨n, rfl⟩
  have htrans (t : ℝ) (hu : 0 ≤ t) : Tendsto (fun n => ∫ x, expTest t hu x ∂P n)
      atTop (𝓝 (limitLaplace θ C t)) := by
    apply (tendsto_rescaled_laplace h ht ha ha' hb hu).congr
    intro n
    change _ = ∫ x : ℝ≥0, Real.exp (-t * x) ∂(law ν n).map (fun k : ℕ => r ^ n * k)
    rw [integral_map measurable_from_nat.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    change Real.exp ((-t * (a ^ θ⁻¹) ^ n) * (k : ℝ)) = Real.exp (-t * ((r ^ n * k : ℝ≥0) : ℝ))
    rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, mul_assoc]
    rfl
  have hidentify {s : ℕ → ℕ} {Q : ProbabilityMeasure ℝ≥0} (hs : Tendsto s atTop atTop)
      (hq : Tendsto (P ∘ s) atTop (𝓝 Q)) (t : ℝ) (hu : 0 ≤ t) :
      (∫ x, expTest t hu x ∂Q) = limitLaplace θ C t :=
    tendsto_nhds_unique
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq) (expTest t hu))
      ((htrans t hu).comp hs)
  obtain ⟨Q, -, u, hu, hQ⟩ := hc.tendsto_subseq hs
  refine ⟨Q, ?_, hidentify hu.tendsto_atTop hQ⟩
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨R, -, w, hw, hR⟩ := hc.tendsto_subseq (fun n => hs (v n))
  have hr' : R = Q := laplace_determines fun n =>
    (hidentify (hv.comp hw.tendsto_atTop) hR n (Nat.cast_nonneg n)).trans
      (hidentify hu.tendsto_atTop hQ n (Nat.cast_nonneg n)).symm
  exact ⟨w, hr' ▸ hR⟩

/-- For `θ > 0` and real `C`, any probability law `Q` concentrated on nonnegative reals
whose transform at every `t ≥ 0` is `limitLaplace θ C t` has finite mean one.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 7;
the mean for the scaling `μ⁻ⁿ Nₙ` is derived here from (10). -/
theorem mean_of_laplace {Q : Measure ℝ} [IsProbabilityMeasure Q] {θ C : ℝ}
    (ht : 0 < θ) (hs : ∀ᵐ x ∂Q, 0 ≤ x)
    (hL : ∀ t : ℝ, 0 ≤ t → (∫ x, Real.exp (-t * x) ∂Q) = limitLaplace θ C t) :
    (∫ x, x ∂Q) = 1 := by
  let u (n : ℕ) := (1 / 2 : ℝ) ^ n
  let g (n : ℕ) (x : ℝ) := (1 - Real.exp (-x * u n)) / u n
  have hu (n : ℕ) : 0 < u n := pow_pos (by norm_num) n
  have hg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g n x := div_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hx) (hu n).le))) (hu n).le
  have hm (x : ℝ) : Monotone fun n => g n x := by
    apply monotone_nat_of_le_succ
    intro n
    have half : u (n + 1) = u n / 2 := by simp [u, pow_succ, div_eq_mul_inv, mul_comm]
    have he : Real.exp (-x * u n) = Real.exp (-x * u (n + 1)) ^ 2 := by
      rw [sq, ← Real.exp_add, half]; congr 1; ring
    dsimp only [g]
    rw [div_le_div_iff₀ (hu n) (hu (n+1)), he, half]
    nlinarith [mul_nonneg (hu n).le (sq_nonneg (1 - Real.exp (-x * (u n / 2))))]
  have hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂Q) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal x ∂Q)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n; dsimp [g]; fun_prop
    · exact .of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (hm x hij)
    · exact .of_forall fun x => (ENNReal.continuous_ofReal.tendsto x).comp
        (exp_scale (t := x) (r := 1 / 2) (by norm_num) (by norm_num))
  have hgen (n : ℕ) : (∫⁻ x, ENNReal.ofReal (g n x) ∂Q) =
      ENNReal.ofReal ((1 - limitLaplace θ C (u n)) / u n) := by
    have hi : Integrable (fun x : ℝ => Real.exp (-x * u n)) Q := by
      apply Integrable.of_bound (by fun_prop) 1
      filter_upwards [hs] with x hx
      simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (hu n).le)
    have hig : Integrable (g n) Q := ((integrable_const (1 : ℝ)).sub hi).div_const (u n)
    rw [← ofReal_integral_eq_lintegral_ofReal hig (hs.mono fun x hx => hg n hx)]
    dsimp only [g]
    rw [integral_div, integral_sub (integrable_const 1) hi]
    simp only [integral_const, probReal_univ, one_smul]
    simp_rw [show ∀ x : ℝ, -x * u n = -(u n) * x by intro x; ring, hL _ (hu n).le]
  simp_rw [hgen] at hlim
  have hu' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), .of_forall hu⟩
  have he := tendsto_nhds_unique hlim ((ENNReal.continuous_ofReal.tendsto 1).comp
    ((laplace_unit_slope ht C).comp hu'))
  rw [integral_eq_lintegral_of_nonneg_ae hs (by fun_prop), he]
  simp

private theorem eq_of_laplace_nonneg {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x)
    (h : ∀ n : ℕ, (∫ x, Real.exp (-(n : ℝ) * x) ∂P) = ∫ x, Real.exp (-(n : ℝ) * x) ∂Q) :
    P = Q := by
  let lift (R : Measure ℝ) [IsProbabilityMeasure R] : ProbabilityMeasure ℝ≥0 :=
    ProbabilityMeasure.map ⟨R, inferInstance⟩ Real.toNNReal
  have e (R : Measure ℝ) [IsProbabilityMeasure R] (hr : ∀ᵐ x ∂R, 0 ≤ x) (n : ℕ) :
      (∫ x, expTest n (Nat.cast_nonneg n) x ∂lift R) = ∫ x, Real.exp (-(n : ℝ) * x) ∂R := by
    change (∫ x : ℝ≥0, Real.exp (-(n : ℝ) * x) ∂R.map Real.toNNReal) = _
    rw [integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (hr.mono fun x hx => by simp [Real.coe_toNNReal _ hx])
  have eq := laplace_determines (P := lift P) (Q := lift Q) fun n =>
    (e P hP n).trans ((h n).trans (e Q hQ n).symm)
  have back (R : Measure ℝ) [IsProbabilityMeasure R] (hr : ∀ᵐ x ∂R, 0 ≤ x) :
      (lift R : Measure ℝ≥0).map ((↑) : ℝ≥0 → ℝ) = R := by
    change (R.map Real.toNNReal).map _ = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact (Measure.map_congr (g := id) (hr.mono fun x hx => Real.coe_toNNReal x hx)).trans
      Measure.map_id
  rw [← back P hP, eq, back Q hQ]

/-- For `C > 0`, let `Q` be a probability law on the reals concentrated on nonnegative values
with Laplace transform `limitLaplace 1 C t` at every `t ≥ 0`. Its conditional law given a
strictly positive value is the exponential distribution with rate `C⁻¹` (mean `C`).
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Corollary 8;
the mean-one scaling is derived from equation (10). -/
theorem positive_law_exponential {Q : Measure ℝ} [IsProbabilityMeasure Q] {C : ℝ}
    (hC : 0 < C) (hs : ∀ᵐ x ∂Q, 0 ≤ x)
    (hL : ∀ t : ℝ, 0 ≤ t → (∫ x, Real.exp (-t * x) ∂Q) = limitLaplace 1 C t) :
    ProbabilityTheory.cond Q (Ioi 0) = ProbabilityTheory.expMeasure C⁻¹ := by
  have hρ := atom_of_laplace zero_lt_one hC hs hL
  simp only [inv_neg, inv_one, Real.rpow_neg_one] at hρ
  have hset : Ioi (0 : ℝ) =ᵐ[Q] ({0} : Set ℝ)ᶜ := hs.mono fun x hx =>
    (show 0 < x ↔ x ≠ 0 from ⟨fun h => h.ne', fun h => hx.lt_of_ne h.symm⟩)
  have hpos : Q.real (Ioi 0) = C⁻¹ := by
    rw [measureReal_congr hset, measureReal_compl (measurableSet_singleton 0), probReal_univ, hρ]
    ring
  have hprob := ProbabilityTheory.cond_isProbabilityMeasure (μ := Q) (s := Ioi 0) (by
    intro hh
    have hz : Q.real (Ioi 0) = 0 := by simp [measureReal_def, hh]
    linarith [inv_pos.mpr hC])
  have hexp := ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hC)
  apply eq_of_laplace_nonneg (P := ProbabilityTheory.cond Q (Ioi 0))
    (Q := ProbabilityTheory.expMeasure C⁻¹)
    ((ProbabilityTheory.ae_cond_mem (μ := Q) measurableSet_Ioi).mono fun x hx => le_of_lt hx)
    (ProbabilityTheory.ae_nonneg_gammaMeasure 1 C⁻¹)
  intro n
  let f (x : ℝ) := Real.exp (-(n : ℝ) * x)
  have hi : Integrable f Q := by
    refine Integrable.of_bound (by dsimp [f]; fun_prop) 1 (hs.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hx)
  have hr := integral_add_compl (measurableSet_singleton (0 : ℝ)) hi
  rw [integral_singleton, ← Measure.restrict_congr_set hset] at hr
  have h0 : f 0 = 1 := by simp [f]
  rw [h0, smul_eq_mul, mul_one, hρ] at hr
  have he (t : ℝ) (hu : 0 ≤ t) :
      (∫ x, Real.exp (-t * x) ∂ProbabilityTheory.expMeasure C⁻¹) = 1 / (1 + C * t) := by
    have hh := ProbabilityTheory.mgf_gammaMeasure_of_lt (a := 1) (r := C⁻¹) (t := -t)
      zero_lt_one (inv_pos.mpr hC) (by linarith [inv_pos.mpr hC])
    change (∫ x, Real.exp (-t * x) ∂ProbabilityTheory.gammaMeasure 1 C⁻¹) = _
    change (∫ x, Real.exp (-t * x) ∂ProbabilityTheory.gammaMeasure 1 C⁻¹) = _ at hh
    rw [hh, Real.rpow_one]
    have h₁ : 0 < 1 + C * t := by positivity
    have h₂ : 0 < C⁻¹ - -t := by linarith [inv_pos.mpr hC]
    field_simp
    rw [sub_neg_eq_add, div_self h₁.ne']
  rw [he _ (Nat.cast_nonneg n), ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, hpos, inv_inv, smul_eq_mul]
  change C * (∫ x in Ioi 0, f x ∂Q) = _
  have hval : (∫ x, f x ∂Q) = 1 - 1/C + (1/C) / (1+C*n) :=
    (hL _ (Nat.cast_nonneg n)).trans (laplace_one hC (Nat.cast_nonneg n))
  have hh : (∫ x in Ioi 0, f x ∂Q) = (1/C) / (1+C*n) := by
    simp only [one_div] at hval ⊢
    linarith only [hr, hval]
  rw [hh]; field_simp

/-- For a probability offspring law with PGF `offspring 1 θ a b` on `[0,1]`, `θ > 0`,
`0 < a < 1`, `b > 0`, the one-founder's rescaled population `(a^(1/θ))^n Nₙ` converges weakly
to a law on the nonnegative reals with mean one, Laplace transform `limitLaplace θ C`, and
mass `1-C^(-1/θ)` at zero, where `C=b/(1-a)`. For `θ=1`, given a positive value the limit is
exponential with rate `1/C`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 7 and Corollary 8;
for the normalization of Proposition 7 the scale used here follows from (10). -/
theorem exists_rescaled_limit_law {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    let C := b / (1 - a)
    ∃ Q : ProbabilityMeasure ℝ, (Q : Measure ℝ) (Iio 0) = 0 ∧
      (∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto
        (fun n => ∫ k : ℕ, f ((a ^ θ⁻¹) ^ n * k) ∂law ν n) atTop (𝓝 (∫ x, f x ∂Q))) ∧
      (∀ t : ℝ, 0 ≤ t → (∫ x, Real.exp (-t * x) ∂Q) = limitLaplace θ C t) ∧
      (Q : Measure ℝ).real {0} = 1 - C ^ (-θ)⁻¹ ∧ (∫ x : ℝ, x ∂Q) = 1 ∧
      (θ = 1 → ProbabilityTheory.cond (Q : Measure ℝ) (Ioi 0) =
        ProbabilityTheory.expMeasure C⁻¹) := by
  intro C
  have hC : 0 < C := div_pos hb (sub_pos.mpr ha')
  obtain ⟨P, hp, htrans⟩ := supercritical_limit h ht ha ha' hb
  let Q : ProbabilityMeasure ℝ := ProbabilityMeasure.map P ((↑) : ℝ≥0 → ℝ)
  have hmap (f : ℝ → ℝ) (hf : Measurable f) : (∫ x, f x ∂Q) = ∫ x : ℝ≥0, f x ∂P :=
    integral_map (by fun_prop : AEMeasurable ((↑) : ℝ≥0 → ℝ) P) hf.aestronglyMeasurable
  have hn : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x :=
    (ae_map_iff (by fun_prop : AEMeasurable ((↑) : ℝ≥0 → ℝ) P) measurableSet_Ici).2
      (.of_forall fun x => x.2)
  have hL (t : ℝ) (hu : 0 ≤ t) : (∫ x, Real.exp (-t*x) ∂Q) = limitLaplace θ C t :=
    (hmap _ (by fun_prop)).trans (htrans t hu)
  refine ⟨Q, ?_, ?_, hL, atom_of_laplace ht hC hn hL, mean_of_laplace ht hn hL, ?_⟩
  · change (Q : Measure ℝ) {x : ℝ | x < 0} = 0
    simpa only [not_le] using ae_iff.mp hn
  · intro f
    let g := f.compContinuous ⟨((↑) : ℝ≥0 → ℝ), NNReal.continuous_coe⟩
    rw [hmap f f.continuous.measurable]
    apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp) g).congr
    intro n
    let r : ℝ≥0 := ⟨a ^ θ⁻¹, (Real.rpow_pos_of_pos ha _).le⟩
    change (∫ x : ℝ≥0, f x ∂(law ν n).map (fun k : ℕ => r ^ n * k)) = _
    rw [integral_map measurable_from_nat.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    change f ((r ^ n * k : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
    rfl
  · rintro rfl
    exact positive_law_exponential hC hn hL

end ThetaLinearFractionalGW
