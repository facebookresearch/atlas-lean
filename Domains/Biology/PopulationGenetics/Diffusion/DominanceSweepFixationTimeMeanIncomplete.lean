/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mean length of an incompletely dominant sweep

`fixationTime_mean_incomplete` proves the expansion in Theorem 3, item 1, of
Ewing, Hermisson, Pfaffelhuber and Rudolf (2011), equation (4.2).
-/

@[expose] public section

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb)

section Helpers

open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator)

/-- Integration along the segment from zero to `x`, with unit interval parameter. -/
private noncomputable def segmentAverage (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..1, f (x * t)

private lemma contDiff_integral_unitInterval {n : ℕ∞} {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ n (Function.uncurry F)) :
    ContDiff ℝ n (fun x => ∫ t in (0 : ℝ)..1, F x t) := by
  have he : (fun x => ∫ t in (0 : ℝ)..1, F x t) =
      (fun x => ∫ t in Ioc (0 : ℝ) 1, F x t) :=
    funext fun _ => intervalIntegral.integral_of_le zero_le_one
  rw [he]
  exact hF.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne

private lemma contDiff_segmentAverage {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (segmentAverage f) := by
  apply contDiff_integral_unitInterval
  exact hf.comp (contDiff_fst.mul contDiff_snd)

private lemma mul_segmentAverage (f : ℝ → ℝ) (x : ℝ) :
    x * segmentAverage f x = ∫ t in (0 : ℝ)..x, f t := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [segmentAverage, intervalIntegral.integral_comp_mul_left f hx]
    simp [smul_eq_mul, mul_inv_cancel_left₀ hx]

private lemma hasDerivAt_scale (α h x : ℝ) :
    HasDerivAt (sweepScale α h) (sweepScaleDensity α h x) x :=
  ((continuous_sweepScaleDensity α h).integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma hasDerivAt_density (α h x : ℝ) :
    HasDerivAt (sweepScaleDensity α h)
      (-2 * α * (h + x * (1 - 2 * h)) * sweepScaleDensity α h x) x := by
  have hd : HasDerivAt (fun y : ℝ => 2 * h * α * y + α * (1 - 2 * h) * y ^ 2)
      (2 * h * α + 2 * α * (1 - 2 * h) * x) x := by
    convert ((hasDerivAt_id' x).const_mul (2 * h * α)).add
      ((hasDerivAt_pow 2 x).const_mul (α * (1 - 2 * h))) using 1
    push_cast
    ring
  refine hd.neg.exp.congr_deriv ?_
  change sweepScaleDensity α h x * -(2 * h * α + 2 * α * (1 - 2 * h) * x) = _
  ring

private noncomputable def scaleAverage (α h : ℝ) : ℝ → ℝ :=
  segmentAverage (sweepScaleDensity α h)

private lemma scaleAverage_pos (α h x : ℝ) : 0 < scaleAverage α h x := by
  have hc : Continuous (fun t => sweepScaleDensity α h (x * t)) :=
    (continuous_sweepScaleDensity α h).comp (by fun_prop)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable _ _) (fun _ _ => exp_pos _) zero_lt_one

/-! ### Smooth occupation potentials -/

private noncomputable def occupationPolynomial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), x ^ k

private lemma occupationPolynomial_mul (n : ℕ) (x : ℝ) :
    (1 - x) * occupationPolynomial n x = 1 - x ^ (n + 1) := by
  rw [occupationPolynomial, mul_comm, geom_sum_mul_neg]

private noncomputable def occupationIntegrand (α h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  scaleAverage α h x ^ 2 * occupationPolynomial n x / sweepScaleDensity α h x

private noncomputable def occupationAverage (α h : ℝ) (n : ℕ) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..1, t * occupationIntegrand α h n (x * t)

private noncomputable def occupationSlope (α h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * sweepScaleDensity α h x / scaleAverage α h x ^ 2 * occupationAverage α h n x

private noncomputable def occupationPotential (α h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ z in x..1, occupationSlope α h n z

private lemma contDiff_density (α h : ℝ) {n : ℕ∞} : ContDiff ℝ n (sweepScaleDensity α h) := by
  unfold sweepScaleDensity
  fun_prop

private lemma contDiff_scaleAverage (α h : ℝ) {n : ℕ∞} : ContDiff ℝ n (scaleAverage α h) :=
  contDiff_segmentAverage (contDiff_density α h)

private lemma contDiff_occupationIntegrand (α h : ℝ) (n : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (occupationIntegrand α h n) := by
  unfold occupationIntegrand
  refine ((contDiff_scaleAverage α h).pow 2 |>.mul ?_).div (contDiff_density α h)
    (fun _ => (exp_pos _).ne')
  unfold occupationPolynomial
  fun_prop

private lemma contDiff_occupationAverage (α h : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (occupationAverage α h n) := by
  apply contDiff_integral_unitInterval
  exact contDiff_snd.mul
    ((contDiff_occupationIntegrand α h n).comp (contDiff_fst.mul contDiff_snd))

private lemma contDiff_occupationSlope (α h : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (occupationSlope α h n) :=
  ((contDiff_const.mul (contDiff_density α h)).div ((contDiff_scaleAverage α h).pow 2)
    (fun x => pow_ne_zero _ (scaleAverage_pos α h x).ne')).mul
    (contDiff_occupationAverage α h n)

private lemma hasDerivAt_occupationPotential (α h : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (occupationPotential α h n) (-occupationSlope α h n x) x := by
  have hc := (contDiff_occupationSlope α h n).continuous
  exact (intervalIntegral.integral_hasStrictDerivAt_left (hc.intervalIntegrable x 1)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

private lemma contDiff_occupationPotential (α h : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (occupationPotential α h n) := by
  refine contDiff_succ_iff_deriv (n := 1) |>.mpr
    ⟨fun x => (hasDerivAt_occupationPotential α h n x).differentiableAt, by simp, ?_⟩
  rw [show deriv (occupationPotential α h n) = -occupationSlope α h n from
    funext (fun x => (hasDerivAt_occupationPotential α h n x).deriv)]
  exact (contDiff_occupationSlope α h n).neg

private lemma sweepScale_eq_mul (α h x : ℝ) :
    sweepScale α h x = x * scaleAverage α h x :=
  (mul_segmentAverage _ _).symm

private lemma occupationAverage_mul_sq (α h : ℝ) (n : ℕ) (x : ℝ) :
    x ^ 2 * occupationAverage α h n x =
      ∫ y in (0 : ℝ)..x, y * occupationIntegrand α h n y := by
  rw [← mul_segmentAverage (fun y => y * occupationIntegrand α h n y) x]
  simp only [occupationAverage, segmentAverage, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

private lemma occupationSlope_eq (α h : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    occupationSlope α h n x =
      2 * sweepScaleDensity α h x / sweepScale α h x ^ 2 *
        (∫ y in (0 : ℝ)..x, y * occupationIntegrand α h n y) := by
  rw [occupationSlope, sweepScale_eq_mul, ← occupationAverage_mul_sq]
  field_simp [(scaleAverage_pos α h x).ne']

private lemma occupationSlope_zero (α h : ℝ) (n : ℕ) :
    occupationSlope α h n 0 = 1 := by
  have hd : sweepScaleDensity α h 0 = 1 := by simp [sweepScaleDensity]
  have hs : scaleAverage α h 0 = 1 := by
    simp [scaleAverage, segmentAverage, hd]
  have hp : occupationPolynomial n 0 = 1 := by
    simp [occupationPolynomial, Finset.sum_eq_single 0]
  norm_num [occupationSlope, occupationAverage, occupationIntegrand, hd, hs, hp, integral_id]

private lemma generator_occupationPotential (α h : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    diffusionGenerator (conditionedSweepDrift α h) (fun x => x * (1 - x))
      (occupationPotential α h n) x = -(1 - x ^ (n + 1)) := by
  have hder : deriv (occupationPotential α h n) = fun x => -occupationSlope α h n x :=
    funext fun x => (hasDerivAt_occupationPotential α h n x).deriv
  rw [diffusionGenerator, hder]
  rcases hx.1.eq_or_lt with rfl | hx₀
  · simp [conditionedSweepDrift, occupationSlope_zero]
  have hS := sweepScale_pos α h hx₀
  have hd : sweepScaleDensity α h x ≠ 0 := (exp_pos _).ne'
  have hAc : Continuous (fun y => y * occupationIntegrand α h n y) :=
    continuous_id.mul (contDiff_occupationIntegrand α h n (k := 1)).continuous
  have hA := (hAc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hR := (((hasDerivAt_density α h x).const_mul 2).div
    ((hasDerivAt_scale α h x).pow 2) (pow_ne_zero _ hS.ne')).mul hA
  have hEq : occupationSlope α h n =ᶠ[𝓝 x] fun z =>
      2 * sweepScaleDensity α h z / sweepScale α h z ^ 2 *
        (∫ y in (0 : ℝ)..z, y * occupationIntegrand α h n y) := by
    filter_upwards [eventually_gt_nhds hx₀] with z hz
    exact occupationSlope_eq α h n hz.ne'
  change x * (1 - x) / 2 * deriv (-occupationSlope α h n) x +
    conditionedSweepDrift α h x * (-occupationSlope α h n x) = _
  have hR' : HasDerivAt (fun z => 2 * sweepScaleDensity α h z / sweepScale α h z ^ 2 *
      (∫ y in (0 : ℝ)..z, y * occupationIntegrand α h n y)) _ x := hR
  rw [deriv.neg, hEq.deriv_eq, hR'.deriv, occupationSlope_eq α h n hx₀.ne',
    conditionedSweepDrift, ite_eq_right hx₀.ne', sweepDrift, ← occupationPolynomial_mul]
  dsimp only [occupationIntegrand, id_eq, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  rw [show scaleAverage α h x = sweepScale α h x / x from
    (eq_div_iff hx₀.ne').2 (by rw [sweepScale_eq_mul, mul_comm])]
  field_simp [hx₀.ne', hd, hS.ne']
  ring

/-- The average scale density on the segment from `x` to one. -/
private noncomputable def tailAverage (α h : ℝ) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..1, sweepScaleDensity α h (x + (1 - x) * t)

private lemma continuous_tailAverage (α h : ℝ) : Continuous (tailAverage α h) := by
  have hc : ContDiff ℝ 1 (tailAverage α h) := by
    apply contDiff_integral_unitInterval
    change ContDiff ℝ 1 (fun p : ℝ × ℝ => sweepScaleDensity α h (p.1 + (1 - p.1) * p.2))
    exact (contDiff_density α h).comp (by fun_prop)
  exact hc.continuous

private lemma sweepScale_sub_eq_mul (α h x : ℝ) :
    sweepScale α h 1 - sweepScale α h x = (1 - x) * tailAverage α h x := by
  rw [show sweepScale α h 1 - sweepScale α h x =
    ∫ y in x..1, sweepScaleDensity α h y from ?_]
  · change _ = (1 - x) * segmentAverage (fun y => sweepScaleDensity α h (x + y)) (1 - x)
    rw [mul_segmentAverage]
    simpa only [add_comm x, zero_add, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (sweepScaleDensity α h)
        (a := 0) (b := 1 - x) x).symm
  · simp only [sweepScale]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_sweepScaleDensity α h).intervalIntegrable 0 x)
      ((continuous_sweepScaleDensity α h).intervalIntegrable x 1), add_sub_cancel_left]

private noncomputable def greenDensity (α h x : ℝ) : ℝ :=
  2 * scaleAverage α h x * tailAverage α h x / (sweepScale α h 1 * sweepScaleDensity α h x)

private lemma continuous_greenDensity (α h : ℝ) : Continuous (greenDensity α h) :=
  ((continuous_const.mul (contDiff_scaleAverage α h (n := 1)).continuous).mul
    (continuous_tailAverage α h)).div (continuous_const.mul (continuous_sweepScaleDensity α h))
    (fun _ => mul_ne_zero (sweepScale_pos α h one_pos).ne' (exp_pos _).ne')

private lemma greenDensity_eq (α h : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    greenDensity α h x = sweepGreen α h 0 x := by
  rw [sweepGreen, ite_eq_left hx.1.le, sweepScale_sub_eq_mul, sweepScale_eq_mul α h x, greenDensity]
  have hS := (sweepScale_pos α h one_pos).ne'
  have hd : sweepScaleDensity α h x ≠ 0 := (exp_pos _).ne'
  field_simp [hx.1.ne', (sub_pos.2 hx.2).ne', hS, hd]

private lemma integral_greenDensity (α h : ℝ) :
    (∫ x in (0 : ℝ)..1, greenDensity α h x) = sweepMeanTime α h :=
  intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun _ hx => greenDensity_eq α h hx)

private lemma occupationPotential_zero (α h : ℝ) (n : ℕ) :
    occupationPotential α h n 0 =
      ∫ x in (0 : ℝ)..1, greenDensity α h x * (1 - x ^ (n + 1)) := by
  -- The factor `x²` in the inner integral cancels the singularity of `1 / S(x)` at zero.
  let C := fun x => (2 * (x ^ 2 / sweepScale α h 1 - x / scaleAverage α h x)) *
    occupationAverage α h n x
  have hC : Continuous C := by
    exact (continuous_const.mul ((continuous_id.pow 2 |>.div_const _).sub
      (continuous_id.div (contDiff_scaleAverage α h (n := 1)).continuous
        (fun x => (scaleAverage_pos α h x).ne')))).mul
      (contDiff_occupationAverage α h n).continuous
  have h0 : C 0 = 0 := by simp [C]
  have h1 : C 1 = 0 := by
    have h := sweepScale_eq_mul α h 1
    simp only [one_mul] at h
    simp [C, h]
  have hc : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt C
      (occupationSlope α h n x - greenDensity α h x * (1 - x ^ (n + 1))) x := by
    intro x hx
    have hCeq : C =ᶠ[𝓝 x] fun z => 2 * (1 / sweepScale α h 1 - 1 / sweepScale α h z) *
        (∫ y in (0 : ℝ)..z, y * occupationIntegrand α h n y) := by
      filter_upwards [eventually_gt_nhds hx.1] with z hz
      rw [← occupationAverage_mul_sq, sweepScale_eq_mul α h z]
      unfold C
      field_simp [hz.ne', (scaleAverage_pos α h z).ne', (sweepScale_pos α h one_pos).ne']
    have hAc : Continuous (fun y => y * occupationIntegrand α h n y) :=
      continuous_id.mul (contDiff_occupationIntegrand α h n (k := 1)).continuous
    have hA := (hAc.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hS := (sweepScale_pos α h hx.1).ne'
    have hD := (((hasDerivAt_scale α h x).inv hS).const_sub
      (1 / sweepScale α h 1)).const_mul 2
    refine ((hD.mul hA).congr_of_eventuallyEq ?_).congr_deriv ?_
    · change C =ᶠ[𝓝 x] fun z => 2 * (1 / sweepScale α h 1 - (sweepScale α h z)⁻¹) *
        (∫ y in (0 : ℝ)..z, y * occupationIntegrand α h n y)
      simpa only [one_div] using hCeq
    rw [occupationSlope_eq α h n hx.1.ne', greenDensity_eq α h hx, sweepGreen,
      ite_eq_left hx.1.le, ← occupationPolynomial_mul]
    dsimp only [occupationIntegrand, id_eq, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    rw [show scaleAverage α h x = sweepScale α h x / x from
      (eq_div_iff hx.1.ne').2 (by rw [sweepScale_eq_mul, mul_comm])]
    have hd : sweepScaleDensity α h x ≠ 0 := (exp_pos _).ne'
    simp only [Pi.inv_apply]
    field_simp [hS, hx.1.ne', (sub_pos.2 hx.2).ne', hd, (sweepScale_pos α h one_pos).ne']
    ring
  have hfi : IntervalIntegrable (occupationSlope α h n) volume 0 1 :=
    (contDiff_occupationSlope α h n).continuous.intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun x => greenDensity α h x * (1 - x ^ (n + 1)))
      volume 0 1 := by
    exact ((continuous_greenDensity α h).mul
      (continuous_const.sub (continuous_id.pow _))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hC.continuousOn hc (hfi.sub hgi)
  rwa [h0, h1, sub_self, intervalIntegral.integral_sub hfi hgi, sub_eq_zero] at h

/-! ### Absorption of the conditioned diffusion -/

-- The finite and countable hitting bounds follow the martingale argument in
-- `KimuraFixationProcess`, using the supermartingale inequality on each hitting event.

/-- For a supermartingale and finitely many times `r ≤ t`, the integral of `Y t` over the event that
`Y r ≤ δ` for one of them is at most that of the constant `δ`. -/
private theorem finite_hit_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (t : ℝ≥0) (δ : ℝ)
    (S : Finset ℝ≥0) (ht : ∀ r ∈ S, r ≤ t) :
    (∫ ω in {ω | ∃ r ∈ S, Y r ω ≤ δ}, Y t ω ∂μ) ≤
      ∫ _ in {ω | ∃ r ∈ S, Y r ω ≤ δ}, δ ∂μ := by
  classical
  revert ht
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S hmax ih =>
    intro ht
    let E : Set Ω := {ω | ∃ r ∈ S, Y r ω ≤ δ}
    let A : Set Ω := {ω | Y a ω ≤ δ} \ E
    have hE : MeasurableSet[ℱ a] E := by
      have heq : E = ⋃ r ∈ S, {ω | Y r ω ≤ δ} := by
        ext ω
        simp [E]
      rw [heq]
      exact Finset.measurableSet_biUnion S fun r hr =>
        measurableSet_le ((hY.stronglyMeasurable r).mono
          (ℱ.mono (hmax r hr).le)).measurable measurable_const
    have hA : MeasurableSet[ℱ a] A :=
      (measurableSet_le (hY.stronglyMeasurable a).measurable measurable_const).diff hE
    have hA0 : MeasurableSet A := ℱ.le a A hA
    have hdis : Disjoint E A := by
      apply Set.disjoint_left.mpr
      intro ω hω hAω
      exact hAω.2 hω
    have heq : {ω | ∃ r ∈ insert a S, Y r ω ≤ δ} = E ∪ A := by
      ext ω
      simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
      change (Y a ω ≤ δ ∨ ω ∈ E) ↔ ω ∈ E ∨ (Y a ω ≤ δ ∧ ω ∉ E)
      tauto
    rw [heq, setIntegral_union hdis hA0 (hY.integrable t).integrableOn
      (hY.integrable t).integrableOn,
      setIntegral_union hdis hA0 (integrable_const δ).integrableOn
        (integrable_const δ).integrableOn]
    refine add_le_add (ih (fun r hr => ht r (Finset.mem_insert_of_mem hr))) ?_
    refine (hY.setIntegral_le (ht a (Finset.mem_insert_self a S)) hA).trans ?_
    exact setIntegral_mono_on (hY.integrable a).integrableOn
      (integrable_const δ).integrableOn hA0 fun ω hω => hω.1

/-- The countable version of `finite_hit_bound` along `min (u k) t`, for `0 ≤ δ`. -/
private theorem countable_hit_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (t : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ) (u : ℕ → ℝ≥0) :
    (∫ ω in {ω | ∃ k, Y (min (u k) t) ω ≤ δ}, Y t ω ∂μ) ≤ δ := by
  classical
  let S : ℕ → Finset ℝ≥0 := fun n => (Finset.range n).image (fun k => min (u k) t)
  let E : ℕ → Set Ω := fun n => {ω | ∃ r ∈ S n, Y r ω ≤ δ}
  have hE : ∀ n, MeasurableSet (E n) := by
    intro n
    have heq : E n = ⋃ r ∈ S n, {ω | Y r ω ≤ δ} := by
      ext ω
      simp [E]
    rw [heq]
    exact Finset.measurableSet_biUnion (S n) fun r _ =>
      measurableSet_le ((hY.stronglyMeasurable r).mono (ℱ.le r)).measurable
        measurable_const
  have hmono : Monotone E := by
    intro n m hnm ω hω
    rcases hω with ⟨r, hr, hYω⟩
    refine ⟨r, ?_, hYω⟩
    exact Finset.image_subset_image (Finset.range_mono hnm) hr
  have heq : (⋃ n, E n) = {ω | ∃ k, Y (min (u k) t) ω ≤ δ} := by
    ext ω
    simp only [mem_iUnion, E, mem_ofPred_eq, S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, r, ⟨k, _, rfl⟩, hω⟩
      exact ⟨k, hω⟩
    · rintro ⟨k, hω⟩
      exact ⟨k + 1, min (u k) t, ⟨k, Nat.lt_succ_self k, rfl⟩, hω⟩
  rw [← heq]
  apply le_of_tendsto (tendsto_setIntegral_of_monotone hE hmono
    (hY.integrable t).integrableOn)
  exact Eventually.of_forall fun n => (finite_hit_bound hY t δ (S n) (by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    exact min_le_right _ _)).trans (by
      calc (∫ _ in E n, δ ∂μ) ≤ ∫ _, δ ∂μ :=
             setIntegral_le_integral (integrable_const δ) (Eventually.of_forall fun _ => hδ)
           _ = δ := by simp)

/-- A continuous nonnegative supermartingale that is zero before a fixed time is zero
at that time almost surely. -/
private theorem fixed_time_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (hnn : ∀ t ω, 0 ≤ Y t ω)
    (hc : ∀ ω, Continuous fun t => Y t ω) (u : ℕ → ℝ≥0) (hu : DenseRange u)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s, s < t → Y s ω = 0 → Y t ω = 0 := by
  let E : ℕ → Set Ω := fun m =>
    {ω | ∃ k, Y (min (u k) t) ω ≤ 1 / ((m : ℝ) + 1)}
  let D : Set Ω := ⋂ m, E m
  have hE : ∀ m, MeasurableSet (E m) := by
    intro m
    have heq : E m = ⋃ k, {ω | Y (min (u k) t) ω ≤ 1 / ((m : ℝ) + 1)} := by
      ext; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_le ((hY.stronglyMeasurable (min (u k) t)).mono
        (ℱ.le _)).measurable measurable_const
  have hD : MeasurableSet D := MeasurableSet.iInter hE
  have hbound : ∀ m : ℕ, (∫ ω in D, Y t ω ∂μ) ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    refine (setIntegral_mono_set (hY.integrable t).integrableOn
      (Eventually.of_forall fun ω => hnn t ω) ?_).trans
        (countable_hit_bound hY t _ (by positivity) u)
    exact Eventually.of_forall fun ω hω => mem_iInter.mp hω m
  have hzero : (∫ ω in D, Y t ω ∂μ) = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall hbound)
    · exact integral_nonneg (hnn t)
  have hae : ∀ᵐ ω ∂μ, ω ∈ D → Y t ω = 0 := by
    apply (ae_restrict_iff' hD).mp
    exact (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω => hnn t ω) (hY.integrable t).integrableOn).mp hzero
  filter_upwards [hae] with ω hω
  intro s hst hs
  apply hω
  apply mem_iInter.mpr
  intro m
  have hδ : 0 < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨k, hr⟩ := hu.exists_mem_open
    ((isOpen_lt (hc ω) continuous_const).inter isOpen_Iio)
    (show ({r | Y r ω < 1 / ((m : ℝ) + 1)} ∩ Iio t).Nonempty from
      ⟨s, by simpa [hs] using hδ, hst⟩)
  refine ⟨k, ?_⟩
  rw [min_eq_left (show u k ≤ t from hr.2.le)]
  exact hr.1.le

/-- A nonnegative supermartingale with continuous paths stays at `0` once it hits `0`. -/
private theorem ae_stay_zero_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hnn : ∀ t ω, 0 ≤ Y t ω) (hc : ∀ ω, Continuous fun t => Y t ω) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → Y s ω = 0 → Y t ω = 0 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ s, s < u k → Y s ω = 0 → Y (u k) ω = 0 :=
    ae_all_iff.mpr fun k => fixed_time_zero hY hnn hc u hu (u k)
  filter_upwards [hall] with ω hω
  intro s t hst hs
  rcases hst.eq_or_lt with rfl | hst
  · exact hs
  · by_contra ht
    obtain ⟨k, hr⟩ := hu.exists_mem_open
      ((isOpen_ne_fun (hc ω) continuous_const).inter isOpen_Ioi)
      (show ({r | Y r ω ≠ 0} ∩ Ioi s).Nonempty from ⟨t, ht, hst⟩)
    exact hr.1 (hω k s hr.2 hs)

private lemma occupationSlope_nonneg (α h : ℝ) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ occupationSlope α h n z := by
  unfold occupationSlope
  refine mul_nonneg (div_nonneg (mul_nonneg zero_le_two (exp_pos _).le) (sq_nonneg _)) ?_
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  unfold occupationIntegrand occupationPolynomial
  exact mul_nonneg ht.1 (div_nonneg (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ => pow_nonneg (mul_nonneg hz ht.1) k)) (exp_pos _).le)

private lemma occupationPotential_nonneg (α h : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ occupationPotential α h n x :=
  intervalIntegral.integral_nonneg hx.2 fun _ hz => occupationSlope_nonneg α h n (hx.1.trans hz.1)

private lemma occupationRate_mem (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - x ^ (n + 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (pow_le_one₀ hx.1 hx.2), sub_le_self _ (pow_nonneg hx.1 _)⟩

private lemma tendsto_occupationRate (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => 1 - x ^ (n + 1)) atTop (𝓝 (if x = 1 then 0 else 1)) := by
  by_cases h : x = 1
  · simp [h]
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (lt_of_le_of_ne hx.2 h)
  simpa [h, pow_succ] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.mul_const x)

section Solution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {α h : ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}

private lemma integrable_solution_comp
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  have hm := hf.measurable.comp ((hX.2.2.1 t).mono (ℱ.le t)).measurable
  exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω => hB _ (hX.1 t ω))

private lemma conditionedDrift_eq (α h x : ℝ) :
    conditionedSweepDrift α h x = sweepDrift α h x +
      (1 - x) * sweepScaleDensity α h x / scaleAverage α h x := by
  by_cases hx : x = 0
  · have hd : sweepScaleDensity α h 0 = 1 := by simp [sweepScaleDensity]
    simp [hx, conditionedSweepDrift, sweepDrift, scaleAverage, segmentAverage, hd]
  simp only [conditionedSweepDrift, hx, ↓reduceIte, sweepScale_eq_mul α h x]
  field_simp [hx, (scaleAverage_pos α h x).ne']

private lemma continuous_conditionedDrift (α h : ℝ) : Continuous (conditionedSweepDrift α h) := by
  rw [show conditionedSweepDrift α h = (fun x => sweepDrift α h x +
    (1 - x) * sweepScaleDensity α h x / scaleAverage α h x) from
    funext (conditionedDrift_eq α h)]
  exact (by fun_prop : Continuous (fun x => α * (h + x * (1 - 2 * h)) * x * (1 - x))).add
    (((continuous_const.sub continuous_id).mul (continuous_sweepScaleDensity α h)).div
      (contDiff_scaleAverage α h (n := 1)).continuous (fun x => (scaleAverage_pos α h x).ne'))

private lemma one_sub_supermartingale (ha : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    Supermartingale (fun t ω => 1 - X t ω) ℱ μ := by
  let b := conditionedSweepDrift α h
  have hbc := continuous_conditionedDrift α h
  let A := fun (t : ℝ≥0) (ω : Ω) => ∫ s in (0 : ℝ)..(t : ℝ), b (X (Real.toNNReal s) ω)
  have hM : Martingale (fun t ω => X t ω - X 0 ω - A t ω) ℱ μ := by
    have heq : diffusionGenerator b (fun x => x * (1 - x)) id = b := by
      funext x
      simp [diffusionGenerator]
    simpa only [A, b, heq, id_eq] using hX.2.2.2 id contDiff_id
  have hI : ∀ t, Integrable (X t) μ := fun t => integrable_solution_comp hX continuous_id t
  have hIA : ∀ t, Integrable (A t) μ := by
    intro t
    convert ((hI t).sub (hI 0)).sub (hM.integrable t) using 1
    funext ω
    change _ = (X t ω - X 0 ω) - (X t ω - X 0 ω - A t ω)
    ring
  have hsub : Submartingale X ℱ μ := by
    refine submartingale_of_setIntegral_le hX.2.2.1 hI fun i j hij s hs => ?_
    have hsm := ℱ.le _ _ hs
    have hm := hM.setIntegral_eq hij hs
    have hA : ∀ t ω, IntervalIntegrable (fun z => b (X (Real.toNNReal z) ω)) volume 0 t :=
      fun t ω => (hbc.comp ((hX.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hmono : ∀ ω, A i ω ≤ A j ω := by
      intro ω
      have he := intervalIntegral.integral_add_adjacent_intervals (hA i ω)
        ((hbc.comp ((hX.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable (i : ℝ) (j : ℝ))
      have hpos : 0 ≤ ∫ z in (i : ℝ)..(j : ℝ), b (X (Real.toNNReal z) ω) := by
        apply intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hij)
        intro z _
        have hx := hX.1 (Real.toNNReal z) ω
        have hq : 0 ≤ h + X (Real.toNNReal z) ω * (1 - 2 * h) := by
          have hv := mul_nonneg hh.1.le (sub_nonneg.2 hx.2)
          have hw := mul_nonneg (sub_nonneg.2 hh.2.le) hx.1
          linarith
        unfold b
        rw [conditionedDrift_eq]
        exact add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg ha.le hq) hx.1) (sub_nonneg.2 hx.2))
          (div_nonneg (mul_nonneg (sub_nonneg.2 hx.2) (exp_pos _).le) (scaleAverage_pos ..).le)
      change A i ω + _ = A j ω at he
      linarith
    have hAint := setIntegral_mono_on (hIA i).integrableOn (hIA j).integrableOn hsm
      (fun ω _ => hmono ω)
    change (∫ ω in s, (X i - X 0 - A i) ω ∂μ) = (∫ ω in s, (X j - X 0 - A j) ω ∂μ) at hm
    rw [integral_sub' ((hI i).sub (hI 0)).integrableOn (hIA i).integrableOn,
      integral_sub' ((hI j).sub (hI 0)).integrableOn (hIA j).integrableOn,
      integral_sub' (hI i).integrableOn (hI 0).integrableOn,
      integral_sub' (hI j).integrableOn (hI 0).integrableOn] at hm
    linarith
  exact (martingale_const ℱ μ (1 : ℝ)).supermartingale.add hsub.neg

private lemma ae_stay_one (ha : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → X s ω = 1 → X t ω = 1 := by
  filter_upwards [ae_stay_zero_of_supermartingale (one_sub_supermartingale ha hh hX)
    (fun t ω => sub_nonneg.2 (hX.1 t ω).2) (fun ω => continuous_const.sub (hX.2.1 ω))]
    with ω hω s t hst hs
  exact (sub_eq_zero.mp (hω s t hst (by simp [hs]))).symm

private lemma integral_occupation
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (n : ℕ) (t : ℝ≥0) :
    let F := fun ω => ∫ s in (0 : ℝ)..(t : ℝ), 1 - X (Real.toNNReal s) ω ^ (n + 1)
    Integrable F μ ∧ ∫ ω, F ω ∂μ =
      occupationPotential α h n 0 - ∫ ω, occupationPotential α h n (X t ω) ∂μ := by
  dsimp only
  let f := occupationPotential α h n
  let F := fun ω => ∫ s in (0 : ℝ)..(t : ℝ), 1 - X (Real.toNNReal s) ω ^ (n + 1)
  have hf := contDiff_occupationPotential α h n
  have hi : ∀ r, Integrable (fun ω => f (X r ω)) μ :=
    fun r => integrable_solution_comp hX hf.continuous r
  have hmEq : (fun (r : ℝ≥0) (ω : Ω) => f (X r ω) - f (X 0 ω) -
      ∫ s in (0 : ℝ)..(r : ℝ),
        diffusionGenerator (conditionedSweepDrift α h) (fun x => x * (1 - x)) f
          (X (Real.toNNReal s) ω)) =
      fun r ω => f (X r ω) - f (X 0 ω) +
        ∫ s in (0 : ℝ)..(r : ℝ), 1 - X (Real.toNNReal s) ω ^ (n + 1) := by
    funext r ω
    simp_rw [f, generator_occupationPotential α h n (hX.1 _ _),
      intervalIntegral.integral_neg, sub_neg_eq_add]
  have hM := hmEq ▸ hX.2.2.2 f hf
  have hF : Integrable F μ := by
    convert (hM.integrable t).sub ((hi t).sub (hi 0)) using 1
    funext ω
    change _ = f (X t ω) - f (X 0 ω) + F ω - (f (X t ω) - f (X 0 ω))
    ring
  have hm := hM.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same, sub_self, zero_add,
    integral_zero] at hm
  change 0 = ∫ ω, (((fun ω => f (X t ω)) - fun ω => f (X 0 ω)) + F) ω ∂μ at hm
  have hstart : (∫ ω, f (X 0 ω) ∂μ) = ∫ _, f 0 ∂μ :=
    integral_congr_ae (hX0.mono fun ω hω => congrArg f hω)
  rw [integral_add' ((hi t).sub (hi 0)) hF, integral_sub' (hi t) (hi 0), hstart] at hm
  simp only [integral_const, probReal_univ, one_smul] at hm
  refine ⟨hF, ?_⟩
  change (∫ ω, F ω ∂μ) = f 0 - ∫ ω, f (X t ω) ∂μ
  linarith

private lemma integral_fixationTime_eq_sweepMeanTime (ha : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    ∫ ω, (fixationTime X ω : ℝ) ∂μ = sweepMeanTime α h := by
  let H := fun (t : ℝ≥0) (ω : Ω) =>
    ∫ s in (0 : ℝ)..(t : ℝ), if X (Real.toNNReal s) ω = 1 then (0 : ℝ) else 1
  let F := fun (n : ℕ) (t : ℝ≥0) (ω : Ω) =>
    ∫ s in (0 : ℝ)..(t : ℝ), 1 - X (Real.toNNReal s) ω ^ (n + 1)
  let U := occupationPotential α h
  let T := sweepMeanTime α h
  have hD : ∀ n t, Integrable (F n t) μ ∧
      ∫ ω, F n t ω ∂μ = U n 0 - ∫ ω, U n (X t ω) ∂μ :=
    integral_occupation hX hX0
  have hUH : Tendsto (fun n => U n 0) atTop (𝓝 T) := by
    change Tendsto (fun n => occupationPotential α h n 0) atTop (𝓝 (sweepMeanTime α h))
    simp_rw [occupationPotential_zero, ← integral_greenDensity,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    let ν := volume.restrict (Ioo (0 : ℝ) 1)
    apply tendsto_integral_of_dominated_convergence (μ := ν) (fun x => ‖greenDensity α h x‖)
    · intro n
      exact ((continuous_greenDensity α h).mul
        (continuous_const.sub (continuous_id.pow _))).aestronglyMeasurable
    · exact ((continuous_greenDensity α h).norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · intro n
      refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
      rw [norm_mul, Real.norm_eq_abs (1 - x ^ (n + 1)),
        abs_of_nonneg (occupationRate_mem n ⟨hx.1.le, hx.2.le⟩).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (occupationRate_mem n ⟨hx.1.le, hx.2.le⟩).2
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
      simpa [hx.2.ne] using (tendsto_occupationRate x ⟨hx.1.le, hx.2.le⟩).const_mul
        (greenDensity α h x)
  have hlim : ∀ t ω, Tendsto (fun n => F n t ω) atTop (𝓝 (H t ω)) := by
    intro t ω
    simp only [F, H, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact (continuous_const.sub (((hX.2.1 ω).comp continuous_real_toNNReal).pow _))
        |>.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine ae_of_all _ fun s => ?_
      have h := occupationRate_mem n (hX.1 (Real.toNNReal s) ω)
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    · exact ae_of_all _ fun s => tendsto_occupationRate _ (hX.1 _ _)
  have hFbound : ∀ n t ω, ‖F n t ω‖ ≤ (t : ℝ) := by
    intro n t ω
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      fun s _ => ?_).trans (by simp)
    have h := occupationRate_mem n (hX.1 (Real.toNNReal s) ω)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hHm : ∀ t, AEStronglyMeasurable (H t) μ := fun t =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hD n t).1.aestronglyMeasurable)
      (ae_of_all _ (hlim t))
  have hHi : ∀ t, Integrable (H t) μ := fun t =>
    Integrable.of_bound (hHm t) t (ae_of_all _ fun ω =>
      le_of_tendsto' ((hlim t ω).norm) (fun n => hFbound n t ω))
  have hH0 : ∀ t ω, 0 ≤ H t ω := fun t ω =>
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun _ _ => by split_ifs <;> norm_num
  have hEF : ∀ t, Tendsto (fun n => ∫ ω, F n t ω ∂μ) atTop (𝓝 (∫ ω, H t ω ∂μ)) := fun t =>
    tendsto_integral_of_dominated_convergence (fun _ => (t : ℝ))
      (fun n => (hD n t).1.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hFbound n t)) (ae_of_all _ (hlim t))
  have hE : ∀ t, ∫ ω, H t ω ∂μ ≤ T := fun t =>
    le_of_tendsto_of_tendsto' (hEF t) hUH fun n => by
      rw [(hD n t).2]
      exact sub_le_self _ (integral_nonneg fun ω => occupationPotential_nonneg α h n (hX.1 t ω))
  have hhit : ∀ᵐ ω ∂μ, ∃ t, X t ω = 1 := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    have hb : ∀ t : ℝ, 0 < t →
        μ {ω | ¬∃ s, X s ω = 1} ≤ ENNReal.ofReal (T / t) := by
      intro t ht
      let r := Real.toNNReal t
      have hsubset : {ω | ¬∃ s, X s ω = 1} ⊆ {ω | t ≤ H r ω} := by
        intro ω hω
        change t ≤ H r ω
        simp only [H, show ∀ s, X s ω ≠ 1 from fun s hs => hω ⟨s, hs⟩,
          ite_false, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
          r, Real.coe_toNNReal _ ht.le, le_rfl]
      refine (measure_mono hsubset).trans ?_
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ ht, mul_comm]
      exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hH0 r)) (hHi r) t).trans (hE r)
    have ht := ENNReal.tendsto_ofReal
      (tendsto_const_nhds (x := T).div_atTop (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
    exact ge_of_tendsto (by simpa using ht)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hb t ht)
  have hafter := ae_stay_one ha hh hX
  have hpaths : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s := by
    filter_upwards [hhit, hafter] with ω ⟨r, hr⟩ hω s
    have hcl : IsClosed {t | X t ω = 1} := isClosed_eq (hX.2.1 ω) continuous_const
    have hfix : X (fixationTime X ω) ω = 1 := hcl.csInf_mem ⟨r, hr⟩ (OrderBot.bddBelow _)
    exact ⟨fun hs => csInf_le (OrderBot.bddBelow _) hs, fun hs => hω _ s hs hfix⟩
  have hH : ∀ t, H t =ᵐ[μ] fun ω => min (t : ℝ) (fixationTime X ω : ℝ) := by
    intro t
    filter_upwards [hpaths] with ω hω
    let τ := (fixationTime X ω : ℝ)
    rw [show H t ω = ∫ s in (0 : ℝ)..(t : ℝ), if X (Real.toNNReal s) ω = 1
        then (0 : ℝ) else 1 from rfl, intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      integral_Ioc_eq_integral_Ioo]
    suffices he : EqOn (fun s => if X (Real.toNNReal s) ω = 1 then (0 : ℝ) else 1)
        ((Ioo (0 : ℝ) τ).indicator (fun _ => (1 : ℝ))) (Ioo 0 t) by
      rw [setIntegral_congr_fun measurableSet_Ioo he, setIntegral_indicator measurableSet_Ioo]
      simp [Ioo_inter_Ioo, τ]
    intro s hs
    have hcond : X (Real.toNNReal s) ω = 1 ↔ τ ≤ s := by
      rw [hω, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le]
    by_cases h : s < τ
    · simp [indicator_of_mem (show s ∈ Ioo (0 : ℝ) τ from ⟨hs.1, h⟩), hcond, h.not_ge]
    · simp [hcond, le_of_not_gt h]
  let V := fun (k : ℕ) ω => min (k : ℝ) (fixationTime X ω : ℝ)
  have hVint : ∀ k, Integrable (V k) μ := fun k =>
    (hHi (k : ℝ≥0)).congr (by simpa [V] using hH (k : ℝ≥0))
  have hVlim : ∀ ω, Tendsto (fun k => V k ω) atTop (𝓝 (fixationTime X ω : ℝ)) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈(fixationTime X ω : ℝ)⌉₊] with k hk
    exact (min_eq_right ((Nat.le_ceil _).trans (by exact_mod_cast hk))).symm
  have hVm : AEMeasurable (fun ω => (fixationTime X ω : ℝ)) μ :=
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hVint k).aestronglyMeasurable)
      (ae_of_all _ hVlim)).aemeasurable
  have hVmono : Monotone V := fun _ _ hab _ => min_le_min_right _ (by exact_mod_cast hab)
  have hVsup : ∀ ω, ⨆ k, ENNReal.ofReal (V k ω) = ENNReal.ofReal (fixationTime X ω : ℝ) :=
    fun ω => tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ hab => ENNReal.ofReal_le_ofReal
      (hVmono hab ω))) (ENNReal.tendsto_ofReal (hVlim ω))
  have hVI : (∫⁻ ω, ENNReal.ofReal (fixationTime X ω : ℝ) ∂μ) ≤ ENNReal.ofReal T := by
    simp_rw [← hVsup]
    rw [lintegral_iSup' (fun k => (hVint k).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun ω _ _ hab => ENNReal.ofReal_le_ofReal (hVmono hab ω))]
    refine iSup_le fun k => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hVint k) (ae_of_all _ fun ω =>
      le_min k.cast_nonneg (NNReal.coe_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    exact (integral_congr_ae (by simpa [V] using (hH (k : ℝ≥0)).symm)).trans_le (hE _)
  have hTfin : Integrable (fun ω => (fixationTime X ω : ℝ)) μ :=
    ⟨hVm.aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (NNReal.coe_nonneg _)] using
        hVI.trans_lt ENNReal.ofReal_lt_top⟩
  have hTV := integral_tendsto_of_tendsto_of_monotone hVint hTfin
    (ae_of_all _ fun ω a b hab => hVmono hab ω) (ae_of_all _ hVlim)
  have hHlim : Tendsto (fun k : ℕ => ∫ ω, H (k : ℝ≥0) ω ∂μ) atTop
      (𝓝 (∫ ω, (fixationTime X ω : ℝ) ∂μ)) :=
    hTV.congr fun k => integral_congr_ae (by simpa [V] using (hH (k : ℝ≥0)).symm)
  have hp : Tendsto (fun k : ℕ => ∫ ω, (if X (k : ℝ≥0) ω = 1 then (0 : ℝ) else 1) ∂μ)
      atTop (𝓝 0) := by
    have hm : ∀ k : ℕ, Measurable (fun ω => if X (k : ℝ≥0) ω = 1 then (0 : ℝ) else 1) :=
      fun k => Measurable.ite
        (measurableSet_eq_fun ((hX.2.2.1 _).mono (ℱ.le _)).measurable measurable_const)
        measurable_const measurable_const
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (hm k).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => by split_ifs <;> norm_num)
      (f := fun _ => (0 : ℝ)) (by
        filter_upwards [hpaths] with ω hω
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop ⌈(fixationTime X ω : ℝ)⌉₊] with k hk
        have hk' : fixationTime X ω ≤ (k : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
        simp [hω _ |>.2 hk'])
  have hLower : ∀ k : ℕ, T - T *
      (∫ ω, (if X (k : ℝ≥0) ω = 1 then (0 : ℝ) else 1) ∂μ) ≤ ∫ ω, H (k : ℝ≥0) ω ∂μ := by
    intro k
    let t : ℝ≥0 := k
    let J := fun ω => if X t ω = 1 then (0 : ℝ) else 1
    have hJi : Integrable J μ := by
      apply Integrable.of_bound (C := 1)
      · exact (Measurable.ite
          (measurableSet_eq_fun ((hX.2.2.1 t).mono (ℱ.le t)).measurable measurable_const)
          measurable_const measurable_const).aestronglyMeasurable
      · exact ae_of_all _ fun ω => by dsimp [J]; split_ifs <;> norm_num
    refine le_of_tendsto_of_tendsto' (hUH.sub (hUH.mul_const (∫ ω, J ω ∂μ))) (hEF t) fun n => ?_
    rw [(hD n t).2]
    apply sub_le_sub_left
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_solution_comp hX (contDiff_occupationPotential α h n).continuous t)
      (hJi.const_mul _) fun ω => ?_
    have hx := hX.1 t ω
    by_cases hw : X t ω = 1
    · simp [J, hw, U, occupationPotential]
    simp only [J, hw, ite_false, mul_one, U, occupationPotential]
    have hi := (contDiff_occupationSlope α h n).continuous
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (μ := volume) 0 (X t ω)) (hi.intervalIntegrable (X t ω) 1)
    have hn : 0 ≤ ∫ y in (0 : ℝ)..X t ω, occupationSlope α h n y :=
      intervalIntegral.integral_nonneg hx.1 fun _ hy => occupationSlope_nonneg α h n hy.1
    linarith
  refine le_antisymm (le_of_tendsto' hHlim fun k => hE _) ?_
  exact le_of_tendsto_of_tendsto' (by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := T)).sub
      (hp.const_mul T)) hHlim hLower

end Solution

/-! ### The exponential integral at an endpoint -/

private noncomputable def expCut (k x : ℝ) : ℝ := 1 - exp (-(k * x))

private lemma expCut_bounds {k x : ℝ} (h : 0 ≤ k * x) :
    0 ≤ expCut k x ∧ expCut k x ≤ 1 ∧ expCut k x ≤ k * x := by
  unfold expCut
  exact ⟨sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 h)),
    sub_le_self _ (exp_pos _).le, by linarith [add_one_le_exp (-(k * x))]⟩

private lemma integral_exp_neg_mul {k x : ℝ} (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..x, exp (-(k * t))) = expCut k x / k := by
  have hc : Continuous (fun y : ℝ => exp (-(k * y))) := by fun_prop
  have hd : ∀ y, HasDerivAt (fun t : ℝ => exp (-(k * t)) / (-k)) (exp (-(k * y))) y := by
    intro y
    have he := ((hasDerivAt_id' y).const_mul k).neg.exp.div_const (-k)
    convert he using 1
    simp only [Pi.neg_apply, mul_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hc.intervalIntegrable _ _), expCut]
  simp only [mul_zero, neg_zero, exp_zero]
  ring

private noncomputable def expCutQuot (k : ℝ) : ℝ → ℝ :=
  fun x => k * segmentAverage (fun y => exp (-(k * y))) x

private lemma continuous_expCutQuot (k : ℝ) : Continuous (expCutQuot k) := by
  have hc : ContDiff ℝ 1 (fun y => exp (-(k * y))) := by fun_prop
  exact continuous_const.mul (contDiff_segmentAverage hc).continuous

private lemma expCutQuot_eq {k x : ℝ} (hk : k ≠ 0) (hx : x ≠ 0) :
    expCutQuot k x = expCut k x / x := by
  have he := mul_segmentAverage (fun y => exp (-(k * y))) x
  rw [integral_exp_neg_mul hk] at he
  apply (eq_div_iff hx).2
  rw [expCutQuot, mul_assoc, mul_comm _ x, he]
  exact mul_div_cancel₀ _ hk

private lemma tendsto_expCutQuot_integral :
    Tendsto (fun k : ℝ => (∫ x in (0 : ℝ)..1, expCutQuot k x) - log k)
      atTop (𝓝 eulerMascheroniConstant) := by
  let g := fun t : ℝ => log t * exp (-t)
  have hgi : IntegrableOn g (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    change (∫ t in Ioi (0 : ℝ), log t * exp (-t)) ≠ 0
    rw [← neg_ne_zero, ← eulerMascheroniConstant_eq_neg_integral_log]
    exact (show 0 < eulerMascheroniConstant by linarith [one_half_lt_eulerMascheroniConstant]).ne'
  have hlim : Tendsto (fun k : ℝ => ∫ t in (0 : ℝ)..k, g t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id
  have hexp : Tendsto (fun k : ℝ => exp (-k) * log k) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    apply squeeze_zero' (g := fun k => k ^ 1 * exp (-k)) ?_ ?_ h
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk using
        mul_nonneg (exp_pos _).le (log_nonneg hk)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
      rw [pow_one, mul_comm k]
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (zero_lt_one.trans_le hk) |>.trans
        (sub_le_self k zero_le_one)) (exp_pos _).le
  rw [eulerMascheroniConstant_eq_neg_integral_log]
  have hc : Tendsto (fun k : ℝ => -(∫ t in (0 : ℝ)..k, g t) - exp (-k) * log k)
      atTop (𝓝 (-(∫ t in Ioi (0 : ℝ), g t))) := by
    simpa only [sub_zero] using hlim.neg.sub hexp
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have hsub : (∫ x in (0 : ℝ)..1, expCutQuot k x) = ∫ t in (0 : ℝ)..k, expCutQuot 1 t := by
    have he : (∫ x in (0 : ℝ)..1, k * expCutQuot 1 (k * x)) =
        ∫ t in (0 : ℝ)..k, expCutQuot 1 t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hk.ne']
      simp [smul_eq_mul, mul_inv_cancel_left₀ hk.ne']
    rw [← he]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    change expCutQuot k x = k * expCutQuot 1 (k * x)
    rw [expCutQuot_eq hk.ne' hx.1.ne', expCutQuot_eq one_ne_zero (mul_pos hk hx.1).ne']
    simp only [expCut, one_mul]
    field_simp
  have hFTC : (∫ t in (0 : ℝ)..k, (expCutQuot 1 t + g t)) = expCut 1 k * log k := by
    have hgi' : IntervalIntegrable g volume 0 k :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).2
        (hgi.mono_set Ioo_subset_Ioi_self)
    have hder : ∀ t ∈ Ioo (0 : ℝ) k, HasDerivAt (fun y => expCut 1 y * log y)
        (expCutQuot 1 t + g t) t := by
      intro t ht
      have hd := (((hasDerivAt_id' t).neg.exp).const_sub 1).mul (hasDerivAt_log ht.1.ne')
      convert hd using 1
      · funext y
        simp [expCut]
      · rw [expCutQuot_eq one_ne_zero ht.1.ne']
        simp only [g, Pi.neg_apply, neg_mul, expCut, one_mul, div_eq_mul_inv]
        ring
    have h0 : Tendsto (fun y => expCut 1 y * log y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlog : Tendsto (fun y : ℝ => y * log y) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using
          (Real.continuous_mul_log.tendsto 0).mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have ht := ((continuous_expCutQuot 1).tendsto 0 |>.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul hlog
      have ht' : Tendsto (fun y => expCutQuot 1 y * (y * log y)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using ht
      refine ht'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← mul_assoc, expCutQuot_eq one_ne_zero (ne_of_gt hy), div_mul_cancel₀ _ (ne_of_gt hy)]
    have hk' : ContinuousAt (fun y => expCut 1 y * log y) k :=
      (by unfold expCut; fun_prop : ContinuousAt (expCut 1) k).mul (continuousAt_log hk.ne')
    simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hk
      hder (((continuous_expCutQuot 1).intervalIntegrable _ _).add hgi') h0
      (hk'.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_add ((continuous_expCutQuot 1).intervalIntegrable _ _)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).2 (hgi.mono_set Ioo_subset_Ioi_self))]
    at hFTC
  rw [hsub]
  unfold expCut at hFTC
  simp only [one_mul] at hFTC
  linarith

private lemma exp_neg_decay {q : ℝ} (hq : 0 < q) :
    Tendsto (fun a : ℝ => exp (-(a * q))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hq)

private lemma mul_exp_neg_bound (x : ℝ) : x * exp (-x) ≤ 1 :=
  (mul_exp_neg_le_exp_neg_one x).trans (exp_le_one_iff.2 (by norm_num))

private lemma abs_exp_neg_sub_le {u v c : ℝ} (hu : c ≤ u) (hv : c ≤ v) :
    |exp (-u) - exp (-v)| ≤ |u - v| * exp (-c) := by
  wlog huv : u ≤ v generalizing u v
  · simpa only [abs_sub_comm (exp (-u)) (exp (-v)), abs_sub_comm u v] using
      this hv hu (le_of_not_ge huv)
  have he : exp (-u) - exp (-v) = exp (-u) * (1 - exp (-(v - u))) := by
    rw [mul_sub, mul_one, ← exp_add, show -u + -(v - u) = -v by ring]
  rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 (neg_le_neg huv))), he,
    abs_of_nonpos (sub_nonpos.2 huv), show -(u - v) = v - u by ring]
  have hc := expCut_bounds (k := 1) (x := v - u) (by simpa using sub_nonneg.2 huv)
  have hd : 1 - exp (-(v - u)) ≤ v - u := by simpa [expCut] using hc.2.2
  calc
    _ ≤ exp (-u) * (v - u) := mul_le_mul_of_nonneg_left hd (exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm (exp (-u))]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg hu)) (sub_nonneg.2 huv)

/-! ### Uniform estimates for the scale integrals -/

private lemma scaledQuadratic_integral_bound {a q d m l : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hl : 0 ≤ l) (hq : m ≤ q) (hd : |d| ≤ 1)
    (hphase : ∀ t ∈ Icc (0 : ℝ) l, m * t ≤ q * t + d * t ^ 2) :
    let R := a * (∫ t in (0 : ℝ)..l, exp (-(a * (q * t + d * t ^ 2))))
    0 ≤ R ∧ R ≤ a * l ∧ R ≤ 1 / m ∧
      |R - expCut (a * q) l / q| ≤ (16 / m ^ 2) * l ∧
      |R - expCut (a * q) l / q| ≤ (16 / m ^ 2) * (2 / (a * m)) := by
  let f := fun t : ℝ => exp (-(a * (q * t + d * t ^ 2)))
  let g := fun t : ℝ => exp (-(a * q * t))
  let e := fun t : ℝ => exp (-(a * (m / 2) * t))
  have hq0 : 0 < q := hm.trans_le hq
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have he : Continuous e := by unfold e; fun_prop
  have hgint : a * (∫ t in (0 : ℝ)..l, g t) = expCut (a * q) l / q := by
    rw [show (∫ t in (0 : ℝ)..l, g t) = expCut (a * q) l / (a * q) from
      integral_exp_neg_mul (mul_pos ha hq0).ne']
    field_simp
  have hbase : ∀ t ∈ Icc (0 : ℝ) l, f t ≤ exp (-(a * m * t)) := by
    intro t ht
    apply exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (hphase t ht) ha.le
    linarith
  have hf1 : ∀ t ∈ Icc (0 : ℝ) l, f t ≤ 1 := fun t ht =>
    (hbase t ht).trans (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (mul_nonneg ha.le hm.le) ht.1)))
  -- Half of the exponential decay controls the quadratic error uniformly in `a * t`.
  have hb : ∀ t ∈ Icc (0 : ℝ) l, a * |f t - g t| ≤ (16 / m ^ 2) * e t := by
    intro t ht
    have ht0 := ht.1
    have h₁ : a * m * t ≤ a * (q * t + d * t ^ 2) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hphase t ht) ha.le
    have h₂ : a * m * t ≤ a * q * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq ha.le) ht0
    have h₃ := abs_exp_neg_sub_le h₁ h₂
    have hd' : |a * (q * t + d * t ^ 2) - a * q * t| ≤ a * t ^ 2 := by
      rw [show a * (q * t + d * t ^ 2) - a * q * t = a * (t ^ 2 * d) by ring,
        abs_mul, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg t) hd) ha.le
    have h₄ := mul_exp_neg_bound (a * m * t / 4)
    have haux : a * t * exp (-(a * m * t / 4)) ≤ 4 / m := by
      apply (le_div_iff₀ hm).2
      calc
        _ = 4 * (a * m * t / 4 * exp (-(a * m * t / 4))) := by ring
        _ ≤ 4 := by linarith
    calc
      _ ≤ a * ((a * t ^ 2) * exp (-(a * m * t))) :=
        mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right hd' (exp_pos _).le))
          ha.le
      _ = (a * t * exp (-(a * m * t / 4))) ^ 2 * e t := by
        dsimp [e]
        rw [mul_pow, sq (exp _), ← exp_add, mul_assoc ((a * t) ^ 2), ← exp_add]
        rw [show -(a * m * t / 4) + -(a * m * t / 4) + -(a * (m / 2) * t) =
          -(a * m * t) by ring]
        ring
      _ ≤ _ := by
        have hq' : (4 / m) ^ 2 = 16 / m ^ 2 := by ring
        rw [← hq']
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (mul_nonneg ha.le ht0) (exp_pos _).le) haux 2)
          (exp_pos _).le
  have he1 : ∀ t ∈ Icc (0 : ℝ) l, e t ≤ 1 := fun t ht =>
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) ht.1))
  have hem : (∫ t in (0 : ℝ)..l, e t) ≤ 2 / (a * m) := by
    rw [show (∫ t in (0 : ℝ)..l, e t) = expCut (a * (m / 2)) l / (a * (m / 2)) from
      integral_exp_neg_mul (by positivity : a * (m / 2) ≠ 0)]
    apply (div_le_iff₀ (by positivity : 0 < a * (m / 2))).2
    rw [show 2 / (a * m) * (a * (m / 2)) = 1 by field_simp]
    exact (expCut_bounds (mul_nonneg (by positivity : 0 ≤ a * (m / 2)) hl)).2.1
  have hdiff : |a * (∫ t in (0 : ℝ)..l, f t) - expCut (a * q) l / q| ≤
      (16 / m ^ 2) * (∫ t in (0 : ℝ)..l, e t) := by
    rw [← hgint, ← mul_sub, ← intervalIntegral.integral_sub
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hl).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ := volume) hl
      (((continuous_const.mul (hf.sub hg)).abs).intervalIntegrable _ _)
      ((continuous_const.mul he).intervalIntegrable _ _)
    intro t ht
    change |a * (f t - g t)| ≤ (16 / m ^ 2) * e t
    simpa only [abs_mul, abs_of_pos ha] using hb t ht
  refine ⟨mul_nonneg ha.le (intervalIntegral.integral_nonneg hl (fun _ _ => (exp_pos _).le)),
    ?_, ?_, ?_, hdiff.trans (mul_le_mul_of_nonneg_left hem (by positivity))⟩
  · apply mul_le_mul_of_nonneg_left _ ha.le
    simpa using intervalIntegral.integral_mono_on (μ := volume) hl (hf.intervalIntegrable _ _)
      intervalIntegrable_const hf1
  · have hi : (∫ t in (0 : ℝ)..l, f t) ≤ ∫ t in (0 : ℝ)..l, exp (-(a * m * t)) :=
      intervalIntegral.integral_mono_on (μ := volume) hl (hf.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => exp (-(a * m * t))).intervalIntegrable _ _) hbase
    refine (mul_le_mul_of_nonneg_left hi ha.le).trans ?_
    rw [integral_exp_neg_mul (mul_pos ha hm).ne']
    have heq : a * (expCut (a * m) l / (a * m)) = expCut (a * m) l / m := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right
      (expCut_bounds (mul_nonneg (mul_pos ha hm).le hl)).2.1 hm.le
  · refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa using intervalIntegral.integral_mono_on (μ := volume) hl (he.intervalIntegrable _ _)
      intervalIntegrable_const he1

private lemma mul_exp_neg_le_div {a m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    a * exp (-(a * m * x)) ≤ 1 / (m * x) := by
  apply (le_div_iff₀ (mul_pos hm hx)).2
  nlinarith only [mul_exp_neg_bound (a * m * x)]

private lemma sq_mul_exp_neg_le {a m x : ℝ} (ha : 0 < a) (hm : 0 < m) (hx : 0 ≤ x) :
    (a * x) ^ 2 * exp (-(a * m * x)) ≤ 4 / m ^ 2 := by
  have h := mul_exp_neg_bound (a * m * x / 2)
  have h0 : 0 ≤ a * m * x / 2 * exp (-(a * m * x / 2)) := by positivity
  have hs := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, ← exp_nat_mul] at hs
  have he : (2 : ℝ) * -(a * m * x / 2) = -(a * m * x) := by ring
  rw [Nat.cast_ofNat, he] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hm)).2
  nlinarith only [hs]

private noncomputable def phaseSlope (h x : ℝ) : ℝ := 2 * (h + x * (1 - 2 * h))

private noncomputable def phaseLower (h : ℝ) : ℝ := min (2 * h) (2 * (1 - h))

private lemma phaseLower_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < phaseLower h :=
  lt_min (mul_pos two_pos hh.1) (mul_pos two_pos (sub_pos.2 hh.2))

private lemma phaseLower_le {h x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    phaseLower h ≤ phaseSlope h x := by
  have hx' : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hL := mul_le_mul_of_nonneg_right (min_le_left (2 * h) (2 * (1 - h))) hx'
  have hR := mul_le_mul_of_nonneg_right (min_le_right (2 * h) (2 * (1 - h))) hx.1
  unfold phaseLower phaseSlope
  linarith

private lemma phaseSlope_zero (h : ℝ) : phaseSlope h 0 = 2 * h := by simp [phaseSlope]

private lemma phaseSlope_one (h : ℝ) : phaseSlope h 1 = 2 * (1 - h) := by
  unfold phaseSlope
  ring

private lemma phase_lower_quadratic {h x l t : ℝ} (hx : 0 ≤ x) (hl : l ≤ 1 - x)
    (ht : t ∈ Icc (0 : ℝ) l) :
    phaseLower h * t ≤ phaseSlope h x * t + (1 - 2 * h) * t ^ 2 := by
  have hm := phaseLower_le (h := h) (x := x + t / 2)
    ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  have := mul_le_mul_of_nonneg_right hm ht.1
  unfold phaseSlope at *
  linarith

private lemma density_exp {a h x : ℝ} :
    sweepScaleDensity a h x = exp (-(a * (phaseSlope h 0 * x + (1 - 2 * h) * x ^ 2))) := by
  rw [sweepScaleDensity, phaseSlope_zero]
  congr 1
  ring

private noncomputable def scaleFraction (a h x : ℝ) : ℝ :=
  sweepScale a h x / sweepScale a h 1

private noncomputable def scaledTail (a h x : ℝ) : ℝ :=
  a * ((sweepScale a h 1 - sweepScale a h x) / sweepScaleDensity a h x)

private lemma scaledTail_eq (a h x : ℝ) :
    scaledTail a h x = a *
      (∫ t in (0 : ℝ)..(1 - x), exp (-(a * (phaseSlope h x * t + (1 - 2 * h) * t ^ 2)))) := by
  rw [scaledTail, sweepScale_sub_eq_mul]
  change a * (((1 - x) * segmentAverage (fun y => sweepScaleDensity a h (x + y)) (1 - x)) /
    sweepScaleDensity a h x) = _
  rw [mul_segmentAverage, ← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [sweepScaleDensity, ← exp_sub, phaseSlope]
  congr 1
  ring

private lemma scaledTail_bounds {a h x : ℝ} (ha : 0 < a) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    let m := phaseLower h
    let J := expCut (a * phaseSlope h 1) (1 - x) / phaseSlope h x
    0 ≤ scaledTail a h x ∧ scaledTail a h x ≤ a * (1 - x) ∧ scaledTail a h x ≤ 1 / m ∧
      |scaledTail a h x - J| ≤ (16 / m ^ 2 + 2 / m ^ 2) * (1 - x) ∧
      |scaledTail a h x - J| ≤ (32 / m ^ 3 + 8 / m ^ 3) / a := by
  let m := phaseLower h
  let l := 1 - x
  let q := phaseSlope h x
  let p := phaseSlope h 1
  have hm : 0 < m := phaseLower_pos hh
  have hl : 0 ≤ l := sub_nonneg.2 hx.2
  have hq : m ≤ q := phaseLower_le hx
  have hp : m ≤ p := phaseLower_le ⟨zero_le_one, le_rfl⟩
  have hq0 := hm.trans_le hq
  have hd : |1 - 2 * h| ≤ 1 := abs_le.2 ⟨by linarith [hh.2], by linarith [hh.1]⟩
  obtain ⟨h0, hlen, hbound, hdiff, herror⟩ := scaledQuadratic_integral_bound ha hm hl hq hd
    (fun _ ht => phase_lower_quadratic hx.1 (le_refl l) ht)
  rw [← scaledTail_eq] at h0 hlen hbound hdiff herror
  have hdexp : |expCut (a * q) l - expCut (a * p) l| ≤
      2 * a * l ^ 2 * exp (-(a * m * l)) := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq ha.le) hl
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha.le) hl
    have heq : a * p * l - a * q * l = (2 * a * l ^ 2) * (1 - 2 * h) := by
      dsimp [p, q, l, phaseSlope]
      ring
    change |1 - exp (-(a * q * l)) - (1 - exp (-(a * p * l)))| ≤ _
    rw [show 1 - exp (-(a * q * l)) - (1 - exp (-(a * p * l))) =
      exp (-(a * p * l)) - exp (-(a * q * l)) by ring]
    refine (abs_exp_neg_sub_le h₂ h₁).trans ?_
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a * l ^ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hd) (exp_pos _).le
  have hscaled : |expCut (a * q) l / q - expCut (a * p) l / q| ≤
      (2 * a * l ^ 2 * exp (-(a * m * l))) / m := by
    rw [← sub_div, abs_div, abs_of_pos hq0]
    exact (div_le_div_of_nonneg_right hdexp hq0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hm hq)
  have hsmall : (2 * a * l ^ 2 * exp (-(a * m * l))) / m ≤ (2 / m ^ 2) * l := by
    have he := mul_exp_neg_bound (a * m * l)
    have he' := mul_le_mul_of_nonneg_right he
      (mul_nonneg (div_nonneg zero_le_two (sq_nonneg m)) hl)
    refine (show 2 * a * l ^ 2 * exp (-(a * m * l)) / m =
      (a * m * l * exp (-(a * m * l))) * ((2 / m ^ 2) * l) by
        field_simp [hm.ne']).le.trans ?_
    simpa only [one_mul] using he'
  have herr : (2 * a * l ^ 2 * exp (-(a * m * l))) / m ≤ (8 / m ^ 3) / a := by
    have he := sq_mul_exp_neg_le ha hm hl
    apply (le_div_iff₀ ha).2
    have he' := mul_le_mul_of_nonneg_right he (show 0 ≤ 2 / m by positivity)
    refine (show 2 * a * l ^ 2 * exp (-(a * m * l)) / m * a =
      (a * l) ^ 2 * exp (-(a * m * l)) * (2 / m) by ring).le.trans ?_
    exact he'.trans_eq (by ring)
  have ht := abs_sub_le (scaledTail a h x) (expCut (a * q) l / q) (expCut (a * p) l / q)
  refine ⟨h0, hlen, hbound, ?_, ?_⟩
  · exact ht.trans ((add_le_add hdiff (hscaled.trans hsmall)).trans_eq (by ring))
  · change _ ≤ (32 / m ^ 3 + 8 / m ^ 3) / a
    change _ ≤ (16 / m ^ 2) * (2 / (a * m)) at herror
    exact ht.trans ((add_le_add herror (hscaled.trans herr)).trans_eq (by ring))

private lemma scaledScale_bounds {a h x : ℝ} (ha : 0 < a) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    let m := phaseLower h
    let p := phaseSlope h 0
    0 ≤ a * sweepScale a h x ∧
    |a * sweepScale a h x - expCut (a * p) x / p| ≤ (16 / m ^ 2) * x ∧
    |a * sweepScale a h x - expCut (a * p) x / p| ≤ (16 / m ^ 2) * (2 / (a * m)) := by
  have hd : |1 - 2 * h| ≤ 1 := abs_le.2 ⟨by linarith [hh.2], by linarith [hh.1]⟩
  obtain ⟨h₀, -, -, h₁, h₂⟩ := scaledQuadratic_integral_bound ha (phaseLower_pos hh) hx.1
    (phaseLower_le (h := h) (x := 0) ⟨le_rfl, zero_le_one⟩) hd
    (fun _ ht => phase_lower_quadratic (x := 0) le_rfl (by
      simpa only [sub_zero] using hx.2) ht)
  simpa only [sweepScale, density_exp] using And.intro h₀ (And.intro h₁ h₂)

private lemma tendsto_scaledScale {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun a : ℝ => a * sweepScale a h x) atTop (𝓝 (1 / phaseSlope h 0)) := by
  let m := phaseLower h
  let p := phaseSlope h 0
  have hp : 0 < p := (phaseLower_pos hh).trans_le (phaseLower_le ⟨le_rfl, zero_le_one⟩)
  have he : Tendsto (fun a => expCut (a * p) x / p) atTop (𝓝 (1 / p)) := by
    simpa only [expCut, sub_zero, mul_assoc] using
      (tendsto_const_nhds.sub (exp_neg_decay (mul_pos hp hx.1))).div_const p
  have hz : Tendsto (fun a : ℝ => a * sweepScale a h x - expCut (a * p) x / p) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine squeeze_zero' (g := fun a => (16 / m ^ 2) * (2 / (a * m)))
      (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact (scaledScale_bounds ha hh ⟨hx.1.le, hx.2⟩).2.2
    · have ht : Tendsto (fun a : ℝ => 2 / (a * m)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (phaseLower_pos hh))
      simpa only [mul_zero] using ht.const_mul (16 / m ^ 2)
  simpa only [sub_add_cancel, zero_add] using hz.add he

private lemma tendsto_scaledTail {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a : ℝ => scaledTail a h x) atTop (𝓝 (1 / phaseSlope h x)) := by
  let m := phaseLower h
  let p := phaseSlope h 1
  let q := phaseSlope h x
  have hp : 0 < p := (phaseLower_pos hh).trans_le (phaseLower_le ⟨zero_le_one, le_rfl⟩)
  have he : Tendsto (fun a => expCut (a * p) (1 - x) / q) atTop (𝓝 (1 / q)) := by
    simpa only [expCut, sub_zero, mul_assoc] using
      (tendsto_const_nhds.sub (exp_neg_decay (mul_pos hp (sub_pos.2 hx.2)))).div_const q
  have hz : Tendsto (fun a : ℝ => scaledTail a h x - expCut (a * p) (1 - x) / q)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine squeeze_zero' (g := fun a => (32 / m ^ 3 + 8 / m ^ 3) / a)
      (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact (scaledTail_bounds ha hh ⟨hx.1.le, hx.2.le⟩).2.2.2.2
    · exact tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  simpa only [sub_add_cancel, zero_add] using hz.add he

private lemma tendsto_scaleFraction {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun a : ℝ => scaleFraction a h x) atTop (𝓝 1) := by
  have hp : 0 < phaseSlope h 0 := (phaseLower_pos hh).trans_le
    (phaseLower_le ⟨le_rfl, zero_le_one⟩)
  have he := (tendsto_scaledScale hh hx).div
    (tendsto_scaledScale hh (x := 1) ⟨zero_lt_one, le_rfl⟩) (one_div_ne_zero hp.ne')
  rw [div_self (one_div_ne_zero hp.ne')] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  change (a * sweepScale a h x) / (a * sweepScale a h 1) = scaleFraction a h x
  exact mul_div_mul_left _ _ ha.ne'

private lemma scaleFraction_error {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ᶠ a : ℝ in atTop, ∀ x ∈ Ioo (0 : ℝ) 1,
      |scaleFraction a h x - expCut (a * phaseSlope h 0) x| ≤ C * x ∧
      a * |scaleFraction a h x - expCut (a * phaseSlope h 0) x| ≤ C / x := by
  let p := phaseSlope h 0
  let m := phaseLower h
  let K := 16 / m ^ 2
  let B := K * (2 / m) + 1 / p ^ 2
  have hm : 0 < m := phaseLower_pos hh
  have hmp : m ≤ p := phaseLower_le ⟨le_rfl, zero_le_one⟩
  have hp := hm.trans_le hmp
  have hK : 0 < K := by dsimp [K]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let C := 2 * p * (K + p * B) + (2 * p / m + 1) / m
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hlow := (tendsto_scaledScale hh (x := 1) ⟨zero_lt_one, le_rfl⟩).eventually
    (Ioi_mem_nhds (show 1 / (2 * p) < 1 / p from one_div_lt_one_div_of_lt hp (by linarith)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlow] with a ha hlow x hx
  let S := a * sweepScale a h 1
  let J := expCut (a * p) x
  have hS : 0 < S := mul_pos ha (sweepScale_pos a h zero_lt_one)
  have hA := scaledScale_bounds ha hh (x := 1) ⟨zero_le_one, le_rfl⟩
  have hxA := scaledScale_bounds ha hh ⟨hx.1.le, hx.2.le⟩
  have hxb := expCut_bounds (mul_nonneg (mul_pos ha hp).le hx.1.le)
  have hB' : |S - 1 / p| ≤ B / a := by
    have h := abs_sub_le S (expCut (a * p) 1 / p) (1 / p)
    have hexp : |expCut (a * p) 1 / p - 1 / p| ≤ (1 / p ^ 2) / a := by
      have he : |expCut (a * p) 1 / p - 1 / p| = exp (-(a * p)) / p := by
        rw [← sub_div, abs_div, abs_of_pos hp]
        simp [expCut, abs_of_pos (exp_pos _)]
      rw [he]
      have hc : a * exp (-(a * p)) ≤ 1 / p := by
        simpa only [mul_one] using mul_exp_neg_le_div (a := a) hp zero_lt_one
      apply (le_div_iff₀ ha).2
      refine (show exp (-(a * p)) / p * a = (a * exp (-(a * p))) / p by ring).le.trans ?_
      exact (div_le_div_of_nonneg_right hc hp.le).trans_eq (by ring)
    have hA' : |S - expCut (a * p) 1 / p| ≤ K * (2 / (a * m)) := hA.2.2
    refine h.trans ((add_le_add hA' hexp).trans_eq ?_)
    dsimp only [B]
    ring
  have hL : scaleFraction a h x = (a * sweepScale a h x) / S :=
    (mul_div_mul_left _ _ ha.ne').symm
  have hdiff : |scaleFraction a h x - J| ≤ (K + p * B) * x / S := by
    rw [hL, div_sub' hS.ne', abs_div, abs_of_pos hS]
    apply div_le_div_of_nonneg_right _ hS.le
    rw [show a * sweepScale a h x - S * J =
      (a * sweepScale a h x - J / p) - J * (S - 1 / p) by ring]
    have hmul : |J * (S - 1 / p)| ≤ p * B * x := by
      rw [abs_mul, abs_of_nonneg hxb.1]
      refine (mul_le_mul hxb.2.2 hB' (abs_nonneg _) (mul_pos (mul_pos ha hp) hx.1).le).trans_eq ?_
      field_simp
    have hxA' : |a * sweepScale a h x - J / p| ≤ K * x := hxA.2.1
    exact (abs_sub _ _).trans ((add_le_add hxA' hmul).trans_eq (by ring))
  have h₁ : |scaleFraction a h x - J| ≤ C * x := by
    refine hdiff.trans ?_
    have hb : 1 / S ≤ 2 * p := by
      calc
        1 / S ≤ 1 / (1 / (2 * p)) :=
          one_div_le_one_div_of_le (by positivity) hlow.le
        _ = 2 * p := by rw [one_div_one_div]
    calc
      _ = ((K + p * B) * x) * (1 / S) := by ring
      _ ≤ ((K + p * B) * x) * (2 * p) := mul_le_mul_of_nonneg_left hb
        (mul_nonneg (add_nonneg hK.le (mul_nonneg hp.le hB.le)) hx.1.le)
      _ ≤ C * x := by
        have hb' : 0 ≤ (2 * p / m + 1) / m := by positivity
        dsimp [C]
        nlinarith [mul_nonneg hb' hx.1.le]
  have hdensity : sweepScaleDensity a h x ≤ exp (-(a * m * x)) := by
    rw [density_exp]
    apply exp_le_exp.2
    have := mul_le_mul_of_nonneg_left
      (phase_lower_quadratic (h := h) (x := 0) le_rfl
        (l := 1) (by simp) ⟨hx.1.le, hx.2.le⟩) ha.le
    linarith
  have hTail := scaledTail_bounds ha hh ⟨hx.1.le, hx.2.le⟩
  have he : 1 - scaleFraction a h x = scaledTail a h x * sweepScaleDensity a h x / S := by
    unfold scaleFraction scaledTail
    have hd : sweepScaleDensity a h x ≠ 0 := (exp_pos _).ne'
    dsimp [S]
    field_simp [ha.ne', hd, (sweepScale_pos a h one_pos).ne']
  have hle : 1 - scaleFraction a h x ≤ (2 * p / m) * exp (-(a * m * x)) := by
    rw [he]
    have hb : 1 / S ≤ 2 * p := by
      have := one_div_le_one_div_of_le (by positivity : 0 < 1 / (2 * p)) hlow.le
      rwa [one_div_one_div] at this
    calc
      _ = (scaledTail a h x * sweepScaleDensity a h x) * (1 / S) := by ring
      _ ≤ ((1 / m) * exp (-(a * m * x))) * (2 * p) :=
        mul_le_mul (mul_le_mul hTail.2.2.1 hdensity (exp_pos _).le (by positivity))
          hb (by positivity) (mul_nonneg (by positivity) (exp_pos _).le)
      _ = _ := by ring
  have hLle : scaleFraction a h x ≤ 1 := (div_le_one (sweepScale_pos a h one_pos)).2
    (sweepScale_mono a h hx.2.le)
  have hpc : exp (-(a * p * x)) ≤ exp (-(a * m * x)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmp ha.le) hx.1.le))
  refine ⟨h₁, ?_⟩
  have hlt := abs_sub_le (scaleFraction a h x) 1 J
  rw [abs_of_nonpos (sub_nonpos.2 hLle), neg_sub] at hlt
  have hj : |1 - J| = exp (-(a * p * x)) := by simp [J, expCut, abs_of_pos (exp_pos _)]
  rw [hj] at hlt
  calc
    a * |scaleFraction a h x - J|
      ≤ a * ((2 * p / m) * exp (-(a * m * x)) + exp (-(a * m * x))) :=
        mul_le_mul_of_nonneg_left (hlt.trans (add_le_add hle hpc)) ha.le
    _ = (2 * p / m + 1) * (a * exp (-(a * m * x))) := by ring
    _ ≤ (2 * p / m + 1) * (1 / (m * x)) :=
      mul_le_mul_of_nonneg_left (mul_exp_neg_le_div hm hx.1) (by positivity)
    _ ≤ C / x := by
      rw [show (2 * p / m + 1) * (1 / (m * x)) = ((2 * p / m + 1) / m) / x by ring]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx.1.le

/-! ### Asymptotics of the Green integral -/

private noncomputable def leadingGreen (a h x : ℝ) : ℝ :=
  2 * expCut (a * phaseSlope h 0) x * expCut (a * phaseSlope h 1) (1 - x) /
    (phaseSlope h x * (x * (1 - x)))

private lemma scaled_greenDensity (a h : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    a * greenDensity a h x = 2 * scaleFraction a h x * scaledTail a h x / (x * (1 - x)) := by
  rw [greenDensity_eq a h hx, sweepGreen, ite_eq_left hx.1.le, scaleFraction, scaledTail]
  field_simp [hx.1.ne', (sub_pos.2 hx.2).ne', (sweepScale_pos a h one_pos).ne',
    show sweepScaleDensity a h x ≠ 0 from (exp_pos _).ne']

private lemma tendsto_integral_unitInterval {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ᶠ a : ℝ in atTop,
      AEStronglyMeasurable (f a) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hb : ∀ᶠ a : ℝ in atTop, ∀ x ∈ Ioo (0 : ℝ) 1, ‖f a x‖ ≤ B)
    (ht : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun a => f a x) atTop (𝓝 (g x))) :
    Tendsto (fun a => ∫ x in (0 : ℝ)..1, f a x) atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) hf ?_
    (integrable_const _) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ ht))
  filter_upwards [hb] with a ha
  exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ ha)

private lemma tendsto_greenDensity_sub_leading {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a => (a * sweepMeanTime a h) - ∫ x in (0 : ℝ)..1, leadingGreen a h x)
      atTop (𝓝 0) := by
  let m := phaseLower h
  let p := phaseSlope h 0
  let r := phaseSlope h 1
  have hm := phaseLower_pos hh
  have hp : 0 < p := hm.trans_le (phaseLower_le ⟨le_rfl, zero_le_one⟩)
  have hr : 0 < r := hm.trans_le (phaseLower_le ⟨zero_le_one, le_rfl⟩)
  obtain ⟨C, hC, hCbound⟩ := scaleFraction_error hh
  let K := 16 / m ^ 2 + 2 / m ^ 2
  let B := 32 / m ^ 3 + 8 / m ^ 3
  let D := 4 * (C / m + p * B) + 8 * C + 4 * K
  have hK : 0 < K := by dsimp [K]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hFMeas : ∀ a, Measurable (leadingGreen a h) := by
    intro a
    unfold leadingGreen expCut phaseSlope
    fun_prop
  have hFi : ∀ a, IntervalIntegrable (leadingGreen a h) volume 0 1 := by
    intro a
    have hG : EqOn (leadingGreen a h) (fun x =>
        2 * expCutQuot (a * p) x * expCutQuot (a * r) (1 - x) / phaseSlope h x) (Ioo 0 1) := by
      intro x hx
      by_cases ha : a = 0
      · simp [ha, leadingGreen, expCut, expCutQuot]
      have hp' := mul_ne_zero ha hp.ne'
      have hr' := mul_ne_zero ha hr.ne'
      change leadingGreen a h x = 2 * expCutQuot (a * p) x *
        expCutQuot (a * r) (1 - x) / phaseSlope h x
      rw [leadingGreen, expCutQuot_eq hp' hx.1.ne',
        expCutQuot_eq hr' (sub_pos.2 hx.2).ne']
      have hq := (hm.trans_le (phaseLower_le (h := h) ⟨hx.1.le, hx.2.le⟩)).ne'
      change 2 * expCut (a * p) x * expCut (a * r) (1 - x) /
        (phaseSlope h x * (x * (1 - x))) = _
      field_simp [hx.1.ne', (sub_pos.2 hx.2).ne', hq]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.congr_fun ?_ hG.symm measurableSet_Ioo
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact ((continuous_const.mul (continuous_expCutQuot _)).mul
      ((continuous_expCutQuot _).comp (continuous_const.sub continuous_id))).continuousOn.div
      (by unfold phaseSlope; fun_prop) (fun x hx => (hm.trans_le (phaseLower_le hx)).ne')
  have hlim : Tendsto (fun a => ∫ x in (0 : ℝ)..1,
      a * greenDensity a h x - leadingGreen a h x) atTop (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine tendsto_integral_unitInterval (B := D) (Eventually.of_forall fun a =>
      ((continuous_const.mul (continuous_greenDensity a h)).measurable.sub
        (hFMeas a)).aestronglyMeasurable) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hCbound] with a ha hc x hx
      let l := 1 - x
      let L := expCut (a * p) x
      let R := expCut (a * r) l / phaseSlope h x
      have hl : 0 < l := sub_pos.2 hx.2
      have hL := expCut_bounds (mul_pos (mul_pos ha hp) hx.1).le
      obtain ⟨hS0, hSlen, hSbound, hSe₁, hSe₂⟩ :=
        scaledTail_bounds ha hh ⟨hx.1.le, hx.2.le⟩
      have hbound : |(scaleFraction a h x - L) * scaledTail a h x +
          L * (scaledTail a h x - R)| ≤
            |scaleFraction a h x - L| * scaledTail a h x + L * |scaledTail a h x - R| := by
        exact (abs_add_le ..).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_nonneg hL.1])
      rw [Real.norm_eq_abs, scaled_greenDensity a h hx]
      change |2 * scaleFraction a h x * scaledTail a h x / (x * l) -
        2 * L * expCut (a * r) l / (phaseSlope h x * (x * l))| ≤ D
      rw [show 2 * scaleFraction a h x * scaledTail a h x / (x * l) -
          2 * L * expCut (a * r) l / (phaseSlope h x * (x * l)) =
          (2 * ((scaleFraction a h x - L) * scaledTail a h x +
            L * (scaledTail a h x - R))) / (x * l) by
          dsimp only [R]
          have hq := (hm.trans_le (phaseLower_le (h := h) ⟨hx.1.le, hx.2.le⟩)).ne'
          field_simp [hx.1.ne', hl.ne', hq]
          ring,
        abs_div, abs_of_pos (mul_pos hx.1 hl), abs_mul, abs_of_pos two_pos]
      apply (div_le_iff₀ (mul_pos hx.1 hl)).2
      -- At each endpoint, use the estimate that provides the vanishing factor in the denominator.
      rcases le_or_gt x (1 / 2) with hleft | hright
      · change scaledTail a h x ≤ 1 / m at hSbound
        have h₁ := mul_le_mul (hc x hx).1 hSbound hS0 (mul_nonneg hC.le hx.1.le)
        have h₂ := mul_le_mul hL.2.2 hSe₂ (abs_nonneg _) (mul_pos (mul_pos ha hp) hx.1).le
        have h₃ : (a * p * x) * (B / a) = p * B * x := by field_simp
        rw [h₃] at h₂
        have h₄ := hbound.trans (add_le_add h₁ h₂)
        have hc' : 0 ≤ C / m + p * B := by positivity
        have hd' : 4 * (C / m + p * B) ≤ D := by
          have h := add_nonneg (mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) hC.le)
            (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hK.le)
          dsimp only [D]
          linarith only [h]
        calc
          _ ≤ 2 * ((C / m + p * B) * x) := by
            apply mul_le_mul_of_nonneg_left _ zero_le_two
            exact h₄.trans_eq (by ring)
          _ ≤ (2 * ((C / m + p * B) * x)) * (2 * l) :=
            le_mul_of_one_le_right (mul_nonneg zero_le_two (mul_nonneg hc' hx.1.le))
              (by dsimp [l]; linarith)
          _ = (4 * (C / m + p * B)) * (x * l) := by ring
          _ ≤ D * (x * l) := mul_le_mul_of_nonneg_right hd' (mul_pos hx.1 hl).le
      · have h₁ := mul_le_mul_of_nonneg_left hSlen (abs_nonneg (scaleFraction a h x - L))
        have h₂ := mul_le_mul_of_nonneg_right (hc x hx).2 hl.le
        have h₃ := mul_le_mul hL.2.1 hSe₁ (abs_nonneg _) zero_le_one
        have h₄ : C / x ≤ 2 * C := by
          apply (div_le_iff₀ hx.1).2
          nlinarith [mul_nonneg hC.le (show 0 ≤ 2 * x - 1 by linarith)]
        have h₅ := hbound.trans (add_le_add (h₁.trans ((by ring :
            |scaleFraction a h x - L| * (a * l) = (a * |scaleFraction a h x - L|) * l).le.trans
            (h₂.trans (mul_le_mul_of_nonneg_right h₄ hl.le)))) h₃)
        have hd' : 8 * C + 4 * K ≤ D := by
          have h : 0 ≤ 4 * (C / m + p * B) := by positivity
          dsimp only [D]
          linarith only [h]
        have h₆ := mul_le_mul_of_nonneg_right hd' (mul_pos hx.1 hl).le
        have h₇ := mul_nonneg (mul_nonneg (show 0 ≤ 2 * C + K by positivity) hl.le)
          (show 0 ≤ 2 * x - 1 by linarith)
        nlinarith only [h₅, h₆, h₇]
    · intro x hx
      have h₁ := (tendsto_scaleFraction hh ⟨hx.1, hx.2.le⟩).const_mul (2 : ℝ)
      have h₂ := tendsto_scaledTail hh hx
      have h₃ : Tendsto (fun a => expCut (a * p) x) atTop (𝓝 1) := by
        simpa only [expCut, sub_zero, mul_assoc] using
          tendsto_const_nhds.sub (exp_neg_decay (mul_pos hp hx.1))
      have h₄ : Tendsto (fun a => expCut (a * r) (1 - x)) atTop (𝓝 1) := by
        simpa only [expCut, sub_zero, mul_assoc] using
          tendsto_const_nhds.sub (exp_neg_decay (mul_pos hr (sub_pos.2 hx.2)))
      have he := ((h₁.mul h₂).div_const (x * (1 - x))).sub
        (((h₃.const_mul 2).mul h₄).div_const (phaseSlope h x * (x * (1 - x))))
      simp only [mul_one, mul_one_div, div_div, sub_self] at he
      exact he.congr fun a => by rw [scaled_greenDensity a h hx, leadingGreen]
  simp only [intervalIntegral.integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards with a
  have hi : IntervalIntegrable (fun x => a * greenDensity a h x) volume 0 1 :=
    ((continuous_greenDensity a h).const_mul a).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi (hFi a),
    intervalIntegral.integral_const_mul, integral_greenDensity]

private lemma tendsto_expCut_mul {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Tendsto (fun a => expCut (a * p) x) atTop (𝓝 1) := by
  simpa only [expCut, mul_assoc, sub_zero] using
    tendsto_const_nhds.sub (exp_neg_decay (mul_pos hp hx))

private lemma tendsto_cross_integral {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    Tendsto (fun a => ∫ x in (0 : ℝ)..1, exp (-(a * r * (1 - x))) * expCutQuot (a * p) x)
      atTop (𝓝 0) := by
  suffices h : Tendsto (fun a => ∫ x in (0 : ℝ)..1,
      exp (-(a * r * (1 - x))) * expCutQuot (a * p) x)
      atTop (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) by simpa using h
  refine tendsto_integral_unitInterval (B := 2 + 2 * p / r) ?_ ?_ ?_
  · filter_upwards with a
    exact ((by fun_prop : Continuous fun x : ℝ => exp (-(a * r * (1 - x)))).mul
      (continuous_expCutQuot _)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha x hx
    have hl : 0 < 1 - x := sub_pos.2 hx.2
    have h := expCut_bounds (mul_pos (mul_pos ha hp) hx.1).le
    rw [expCutQuot_eq (mul_pos ha hp).ne' hx.1.ne', Real.norm_of_nonneg
      (mul_nonneg (exp_pos _).le (div_nonneg h.1 hx.1.le))]
    rcases le_or_gt x (1 / 2) with hleft | hright
    · have h₁ : expCut (a * p) x / x ≤ a * p := (div_le_iff₀ hx.1).2 h.2.2
      have h₂ := mul_exp_neg_le_div (a := a) hr hl
      calc
        _ ≤ exp (-(a * r * (1 - x))) * (a * p) := mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
        _ = p * (a * exp (-(a * r * (1 - x)))) := by ring
        _ ≤ p * (1 / (r * (1 - x))) := mul_le_mul_of_nonneg_left h₂ hp.le
        _ ≤ 2 + 2 * p / r := by
          have h₃ : 1 / (r * (1 - x)) ≤ 2 / r := by
            apply (div_le_iff₀ (mul_pos hr hl)).2
            rw [show 2 / r * (r * (1 - x)) = 2 * (1 - x) by field_simp]
            linarith
          refine (mul_le_mul_of_nonneg_left h₃ hp.le).trans ?_
          rw [show p * (2 / r) = 2 * p / r by ring]
          exact le_add_of_nonneg_left zero_le_two
    · have h₁ : expCut (a * p) x / x ≤ 2 := (div_le_iff₀ hx.1).2 (by linarith [h.2.1])
      have h₂ : exp (-(a * r * (1 - x))) ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.2 (mul_pos (mul_pos ha hr) hl).le)
      exact (mul_le_mul h₂ h₁ (div_nonneg h.1 hx.1.le) zero_le_one).trans (by
        have : 0 ≤ 2 * p / r := by positivity
        linarith)
  · intro x hx
    have ht := (exp_neg_decay (mul_pos hr (sub_pos.2 hx.2))).mul
      ((tendsto_expCut_mul hp hx.1).div_const x)
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [expCutQuot_eq (mul_pos ha hp).ne' hx.1.ne', mul_assoc]

private noncomputable def bulkTerm (h x : ℝ) : ℝ :=
  -2 * (1 - 2 * h) ^ 2 / (h * (1 - h) * phaseSlope h x)

private lemma continuousOn_bulkTerm {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (bulkTerm h) (Icc (0 : ℝ) 1) :=
  continuousOn_const.div (by unfold phaseSlope; fun_prop) (fun _ hx =>
    mul_ne_zero (mul_pos hh.1 (sub_pos.2 hh.2)).ne'
      ((phaseLower_pos hh).trans_le (phaseLower_le hx)).ne')

private lemma integral_bulkTerm {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, bulkTerm h x) =
      ((1 - 2 * h) * (log h - log (1 - h))) / (h * (1 - h)) := by
  let d := 1 - 2 * h
  let A := -d / (h * (1 - h))
  have hq : ∀ x ∈ Icc (0 : ℝ) 1, 0 < phaseSlope h x :=
    fun _ hx => (phaseLower_pos hh).trans_le (phaseLower_le hx)
  have hder : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y => A * log (phaseSlope h y)) (bulkTerm h x) x := by
    intro x hx
    have hd : HasDerivAt (phaseSlope h) (2 * d) x := by
      have he : (2 : ℝ) * (1 * (1 - 2 * h)) = 2 * d := by rw [one_mul]
      exact ((((hasDerivAt_id' x).mul_const (1 - 2 * h)).const_add h).const_mul 2).congr_deriv he
    refine (hd.log (hq x hx).ne' |>.const_mul A).congr_deriv ?_
    unfold bulkTerm
    dsimp [A, d]
    field_simp [hh.1.ne', (sub_pos.2 hh.2).ne', (hq x hx).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hder x (by rwa [uIcc_of_le zero_le_one] at hx))
    ((continuousOn_bulkTerm hh).intervalIntegrable_of_Icc zero_le_one),
    phaseSlope_one, phaseSlope_zero, log_mul two_ne_zero hh.1.ne',
    log_mul two_ne_zero (sub_pos.2 hh.2).ne']
  dsimp [A, d]
  ring

private lemma tendsto_bulk_integral {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a => ∫ x in (0 : ℝ)..1,
      bulkTerm h x * expCut (a * phaseSlope h 0) x * expCut (a * phaseSlope h 1) (1 - x))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, bulkTerm h x)) := by
  let m := phaseLower h
  have hm := phaseLower_pos hh
  have hp := hm.trans_le (phaseLower_le (h := h) (x := 0) ⟨le_rfl, zero_le_one⟩)
  have hr := hm.trans_le (phaseLower_le (h := h) (x := 1) ⟨zero_le_one, le_rfl⟩)
  refine tendsto_integral_unitInterval (B := 2 * (1 - 2 * h) ^ 2 / (h * (1 - h) * m)) ?_ ?_ ?_
  · filter_upwards with a
    have hb : Measurable (bulkTerm h) := by unfold bulkTerm phaseSlope; fun_prop
    have hc₁ : Continuous (fun x => expCut (a * phaseSlope h 0) x) := by
      unfold expCut
      fun_prop
    have hc₂ : Continuous (fun x => expCut (a * phaseSlope h 1) (1 - x)) := by
      unfold expCut
      fun_prop
    exact ((hb.mul hc₁.measurable).mul hc₂.measurable).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha x hx
    have hq := phaseLower_le (h := h) ⟨hx.1.le, hx.2.le⟩
    have hl := expCut_bounds (mul_pos (mul_pos ha hp) hx.1).le
    have hr := expCut_bounds (mul_pos (mul_pos ha hr) (sub_pos.2 hx.2)).le
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hl.1, Real.norm_of_nonneg hr.1]
    refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hl.1) hr.2.1).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hl.2.1).trans ?_)
    rw [bulkTerm, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (mul_pos hh.1 (sub_pos.2 hh.2)) (hm.trans_le hq)),
      show -2 * (1 - 2 * h) ^ 2 = -(2 * (1 - 2 * h) ^ 2) by ring,
      abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 - 2 * h) ^ 2)]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hh.1 (sub_pos.2 hh.2)) hm)
      (mul_le_mul_of_nonneg_left hq (mul_pos hh.1 (sub_pos.2 hh.2)).le)
  · intro x hx
    simpa only [mul_one] using ((tendsto_expCut_mul hp hx.1).const_mul (bulkTerm h x)).mul
      (tendsto_expCut_mul hr (sub_pos.2 hx.2))

private noncomputable def asymptoticNumerator (h a : ℝ) : ℝ :=
  log (2 * a) + eulerMascheroniConstant + (2 - 3 * h) * log h + (3 * h - 1) * log (1 - h)

private lemma tendsto_leadingGreen_integral {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a => (∫ x in (0 : ℝ)..1, leadingGreen a h x) -
      asymptoticNumerator h a / (h * (1 - h))) atTop (𝓝 0) := by
  let p := phaseSlope h 0
  let r := phaseSlope h 1
  have hp : 0 < p := (phaseLower_pos hh).trans_le (phaseLower_le ⟨le_rfl, zero_le_one⟩)
  have hr : 0 < r := by dsimp [r]; rw [phaseSlope_one]; linarith [hh.2]
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  let F := fun a x => expCutQuot (a * p) x
  let G := fun a x => expCutQuot (a * r) x
  let B := fun a x => bulkTerm h x * expCut (a * p) x * expCut (a * r) (1 - x)
  let L := fun a x => exp (-(a * r * (1 - x))) * F a x
  let R := fun a x => exp (-(a * p * (1 - x))) * G a x
  have hEq : ∀ a : ℝ, 0 < a → (∫ x in (0 : ℝ)..1, leadingGreen a h x) =
      ((∫ x in (0 : ℝ)..1, F a x) - ∫ x in (0 : ℝ)..1, L a x) / h +
      ((∫ x in (0 : ℝ)..1, G a x) - ∫ x in (0 : ℝ)..1, R a x) / (1 - h) +
      ∫ x in (0 : ℝ)..1, B a x := by
    intro a ha
    have hPF : ∀ x ∈ Ioo (0 : ℝ) 1, leadingGreen a h x =
        (F a x - L a x) / h + (G a (1 - x) - R a (1 - x)) / (1 - h) + B a x := by
      intro x hx
      have hq := ((phaseLower_pos hh).trans_le (phaseLower_le (h := h) ⟨hx.1.le, hx.2.le⟩)).ne'
      have dx := (sub_pos.2 hx.2).ne'
      simp only [F, G, L, R, B, leadingGreen, sub_sub_cancel, bulkTerm,
        expCutQuot_eq (mul_pos ha hp).ne' hx.1.ne', expCutQuot_eq (mul_pos ha hr).ne' dx]
      simp only [p, r, expCut]
      field_simp [hh.1.ne', h1.ne', hx.1.ne', dx, hq]
      simp only [phaseSlope]
      ring
    have hiF : IntervalIntegrable (fun x => F a x) volume 0 1 :=
      (continuous_expCutQuot _).intervalIntegrable _ _
    have hiL : IntervalIntegrable (fun x => L a x) volume 0 1 :=
      ((by fun_prop : Continuous fun x : ℝ => exp (-(a * r * (1 - x)))).mul
        (continuous_expCutQuot _)).intervalIntegrable _ _
    have hcG : Continuous (fun x => G a x) := continuous_expCutQuot _
    have hcR : Continuous (fun x => R a x) :=
      (by fun_prop : Continuous fun x : ℝ => exp (-(a * p * (1 - x)))).mul
        (continuous_expCutQuot _)
    have hrefl : Continuous (fun x : ℝ => 1 - x) := by fun_prop
    have hiG : IntervalIntegrable (fun x => G a (1 - x)) volume 0 1 :=
      (hcG.comp hrefl).intervalIntegrable _ _
    have hiR : IntervalIntegrable (fun x => R a (1 - x)) volume 0 1 :=
      (hcR.comp hrefl).intervalIntegrable _ _
    have hc₁ : Continuous (fun x => expCut (a * p) x) := by unfold expCut; fun_prop
    have hc₂ : Continuous (fun x => expCut (a * r) (1 - x)) := by unfold expCut; fun_prop
    have hiB : IntervalIntegrable (B a) volume 0 1 :=
      (((continuousOn_bulkTerm hh).mul hc₁.continuousOn).mul
        hc₂.continuousOn).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hPF,
      intervalIntegral.integral_add (((hiF.sub hiL).div_const _).add
        ((hiG.sub hiR).div_const _)) hiB,
      intervalIntegral.integral_add ((hiF.sub hiL).div_const _) ((hiG.sub hiR).div_const _),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hiF hiL, intervalIntegral.integral_sub hiG hiR,
      intervalIntegral.integral_comp_sub_left (G a), intervalIntegral.integral_comp_sub_left (R a)]
    simp only [sub_self, sub_zero]
  have hF := tendsto_expCutQuot_integral.comp (tendsto_id.atTop_mul_const hp)
  have hG := tendsto_expCutQuot_integral.comp (tendsto_id.atTop_mul_const hr)
  have hL := tendsto_cross_integral hp hr
  have hR := tendsto_cross_integral hr hp
  have hB := tendsto_bulk_integral hh
  let K := (1 - 2 * h) * (log h - log (1 - h)) / (h * (1 - h))
  have hlim :=
    (((hF.sub hL).div_const h).add ((hG.sub hR).div_const (1 - h))).add hB |>.sub
      (tendsto_const_nhds (x := eulerMascheroniConstant / h +
        eulerMascheroniConstant / (1 - h) + K))
  rw [integral_bulkTerm hh] at hlim
  simp only [K, sub_zero, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [hEq a ha]
  have hlogp : log (a * p) = log (2 * a) + log h := by
    dsimp [p]
    rw [phaseSlope_zero, show a * (2 * h) = (2 * a) * h by ring,
      log_mul (mul_pos two_pos ha).ne' hh.1.ne']
  have hlogr : log (a * r) = log (2 * a) + log (1 - h) := by
    dsimp [r]
    rw [phaseSlope_one, show a * (2 * (1 - h)) = (2 * a) * (1 - h) by ring,
      log_mul (mul_pos two_pos ha).ne' h1.ne']
  change (((∫ x in (0 : ℝ)..1, F a x) - log (a * p)) - ∫ x in (0 : ℝ)..1, L a x) / h +
      (((∫ x in (0 : ℝ)..1, G a x) - log (a * r)) - ∫ x in (0 : ℝ)..1, R a x) / (1 - h) +
      (∫ x in (0 : ℝ)..1, B a x) - _ = _
  rw [hlogp, hlogr, asymptoticNumerator]
  field_simp [hh.1.ne', h1.ne']
  ring

private lemma tendsto_sweepMeanTime_expansion {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a => a * sweepMeanTime a h -
      asymptoticNumerator h a / (h * (1 - h))) atTop (𝓝 0) := by
  have h := (tendsto_greenDensity_sub_leading hh).add (tendsto_leadingGreen_integral hh)
  simpa only [sub_add_sub_cancel, add_zero] using h

end Helpers

/-- **Mean length of an incompletely dominant sweep.** Let `0 < h < 1`. For every sample space
`Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such
that, for every `α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α h`
with `X_α 0 = 0` almost surely, the fixation times `T*_α = fixationTime X_α` satisfy

`E[T*_α] = (log (2α) + γ + (2 - 3h) log h + (3h - 1) log (1 - h)) / (α h (1 - h)) + o(1 / α)`

as `α → ∞`, with `γ` the Euler–Mascheroni constant.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 3, item 1, equation (4.2); O. van Herwaarden and N. van der Wal, *Extinction time and age of
an allele in a large finite population*, Theor. Popul. Biol. 61 (2002) 311–318. -/
public theorem fixationTime_mean_incomplete (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) (Ω : Type)
    [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α -
        (log (2 * α) + eulerMascheroniConstant + (2 - 3 * h) * log h +
          (3 * h - 1) * log (1 - h)) / (α * h * (1 - h))) =o[atTop] fun α => 1 / α
    := by
  apply isLittleO_of_tendsto'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα using
      fun hz => ((one_div_ne_zero hα.ne') hz).elim)
  refine (tendsto_sweepMeanTime_expansion hh).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have := hμ α
  rw [integral_fixationTime_eq_sweepMeanTime hα hh (hX α hα) (hX0 α hα)]
  unfold asymptoticNumerator
  field_simp [hα.ne', hh.1.ne', (sub_pos.2 hh.2).ne']

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
