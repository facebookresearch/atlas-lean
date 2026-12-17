/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


public section

/-!
# Minimum-effort interception and proportional navigation

Integral trajectories and weighted effort for measurable interception commands.

## Main results

- `WantedExt.Physics.interceptDisplacement`: integral transverse displacement.
- `WantedExt.Physics.interceptVelocity`: integral transverse velocity.
- `WantedExt.Physics.interceptZeroEffortMiss`: miss without further acceleration.
- `WantedExt.Physics.interceptEffort`: weighted acceleration effort.
- `WantedExt.Physics.InterceptAdmissible`: measurable commands with finite weighted effort,
  integrable terminal miss, and locally integrable acceleration before interception.
- `WantedExt.Physics.minimumEffort_intercept_proportionalNavigation`: weighted optimality,
  almost-everywhere uniqueness, feedback, trajectory derivatives, and terminal limits for
  positive navigation ratios on a nondegenerate horizon.

Source: S. He and C.-H. Lee, "Optimality of error dynamics in missile guidance problems",
Journal of Guidance, Control, and Dynamics 41(7), 1624–1633 (2018), Section IV.A,
equations (35)–(39).
-/

open Set Filter MeasureTheory
open scoped Topology

namespace WantedExt.Physics

/-- Relative transverse displacement with initial state `(y₀, v₀)` at time `t₀`, constant target
acceleration `aT`, and interceptor acceleration command `u`, in integral form:
`y(t) = y₀ + v₀ (t - t₀) + (1 / 2) aT (t - t₀)² - ∫_{[t₀, t]} (t - τ) u(τ) dτ`.
For `t ≥ t₀` this is the integral form of `y'' = aT - u` with `y(t₀) = y₀` and `y'(t₀) = v₀`. -/
@[expose]
public noncomputable def interceptDisplacement (t₀ y₀ v₀ aT : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ + v₀ * (t - t₀) + 1 / 2 * aT * (t - t₀) ^ 2 -
    ∫ τ in Icc t₀ t, (t - τ) * u τ

/-- Relative transverse velocity before interception, in integral form, for initial velocity `v₀`
at time `t₀`, constant target acceleration `aT`, and interceptor acceleration command `u`:
`v(t) = v₀ + aT (t - t₀) - ∫_{[t₀, t]} u(τ) dτ`.
For `t ≥ t₀` this is the integral form of `v' = aT - u` with `v(t₀) = v₀`. -/
@[expose]
public noncomputable def interceptVelocity (t₀ v₀ aT : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  v₀ + aT * (t - t₀) - ∫ τ in Icc t₀ t, u τ

/-- The miss if the interceptor applies no further acceleration from time `t`. -/
@[expose]
public noncomputable def interceptZeroEffortMiss (t₀ tf y₀ v₀ aT : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  interceptDisplacement t₀ y₀ v₀ aT u t +
    interceptVelocity t₀ v₀ aT u t * (tf - t) + 1 / 2 * aT * (tf - t) ^ 2

/-- Acceleration effort with terminal weight `1 / (tf - t) ^ (N - 3)` over the interval
`[t₀, tf]`: `(1 / 2) ∫_{[t₀, tf]} u(t)² / (tf - t) ^ (N - 3) dt`. -/
@[expose]
public noncomputable def interceptEffort (t₀ tf N : ℝ) (u : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2 / (tf - t) ^ (N - 3)

/-- Measurable commands of finite weighted effort, with integrable terminal miss
and locally integrable acceleration before interception. -/
@[expose]
public def InterceptAdmissible (t₀ tf N : ℝ) (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc t₀ tf)) ∧
    IntegrableOn (fun t => u t ^ 2 / (tf - t) ^ (N - 3)) (Icc t₀ tf) ∧
    IntegrableOn (fun t => (tf - t) * u t) (Icc t₀ tf) ∧
    ∀ t ∈ Ico t₀ tf, IntegrableOn u (Icc t₀ t)

private theorem intercept_constraint (t₀ tf y₀ v₀ aT : ℝ) (u : ℝ → ℝ) :
    interceptDisplacement t₀ y₀ v₀ aT u tf = 0 ↔
      ∫ t in Icc t₀ tf, (tf - t) * u t =
        y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2 := by
  unfold interceptDisplacement
  rw [sub_eq_zero, eq_comm]

private theorem intercept_power_integrable (t₀ tf t p : ℝ) (ht : t₀ ≤ t)
    (hp : -1 < p) : IntegrableOn (fun s : ℝ => (tf - s) ^ p) (Icc t₀ t) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
  have h := (intervalIntegral.intervalIntegrable_rpow' hp
    (a := tf - t) (b := tf - t₀)).comp_sub_left tf
  convert h.symm using 1 <;> ring

private theorem intercept_power_integral (t₀ tf t p : ℝ) (ht : t₀ ≤ t)
    (hp : -1 < p) :
    ∫ s in Icc t₀ t, (tf - s) ^ p =
      ((tf - t₀) ^ (p + 1) - (tf - t) ^ (p + 1)) / (p + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ p) tf,
    integral_rpow (Or.inl hp)]

private theorem intercept_power_moment (x p : ℝ) (hx : 0 < x) :
    x * x ^ (p - 2) = x ^ (p - 1) := by
  rw [Real.rpow_sub hx p 2, Real.rpow_sub hx p 1]
  norm_num
  field_simp

private theorem intercept_power_square (x p c : ℝ) (hx : 0 < x) :
    (c * x ^ (p - 2)) ^ 2 / x ^ (p - 3) = c ^ 2 * x ^ (p - 1) := by
  rw [Real.rpow_sub hx p 2, Real.rpow_sub hx p 3, Real.rpow_sub hx p 1]
  have hxp := (Real.rpow_pos_of_pos hx p).ne'
  norm_num
  field_simp

private theorem intercept_ae_before (t₀ tf : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ tf), t ∈ Ico t₀ tf := by
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume))]
  exact ae_restrict_mem measurableSet_Ico

private theorem intercept_command_continuous (t₀ tf c p : ℝ) :
    ContinuousOn (fun t : ℝ => c * (tf - t) ^ p) (Ico t₀ tf) := by
  apply continuousOn_const.mul
  apply (continuousOn_const.sub continuousOn_id).rpow_const
  intro t ht
  exact Or.inl (sub_pos.mpr ht.2).ne'

private theorem intercept_command_admissible (t₀ tf N c : ℝ) (horizon : t₀ < tf)
    (hN : 0 < N) :
    InterceptAdmissible t₀ tf N (fun t : ℝ => c * (tf - t) ^ (N - 2)) := by
  have hm := intercept_ae_before t₀ tf
  have hp : -1 < N - 1 := by linarith
  have hi := intercept_power_integrable t₀ tf tf (N - 1) horizon.le hp
  have hc := intercept_command_continuous t₀ tf c (N - 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume))]
    exact hc.aestronglyMeasurable measurableSet_Ico
  · apply (hi.const_mul (c ^ 2)).congr
    filter_upwards [hm] with t ht
    exact (intercept_power_square (tf - t) N c (sub_pos.mpr ht.2)).symm
  · apply (hi.const_mul c).congr
    filter_upwards [hm] with t ht
    rw [← mul_assoc, mul_comm (tf - t) c, mul_assoc,
      intercept_power_moment (tf - t) N (sub_pos.mpr ht.2)]
  · intro t ht
    apply ContinuousOn.integrableOn_Icc
    apply continuousOn_const.mul
    apply (continuousOn_const.sub continuousOn_id).rpow_const
    intro s hs
    exact Or.inl (sub_pos.mpr (lt_of_le_of_lt hs.2 ht.2)).ne'

private theorem intercept_command_moment (t₀ tf N c : ℝ) (horizon : t₀ < tf)
    (hN : 0 < N) :
    ∫ t in Icc t₀ tf, (tf - t) * (c * (tf - t) ^ (N - 2)) =
      c * (tf - t₀) ^ N / N := by
  have hm := intercept_ae_before t₀ tf
  calc
    _ = ∫ t in Icc t₀ tf, c * (tf - t) ^ (N - 1) := by
      apply integral_congr_ae
      filter_upwards [hm] with t ht
      rw [← mul_assoc, mul_comm (tf - t) c, mul_assoc,
        intercept_power_moment (tf - t) N (sub_pos.mpr ht.2)]
    _ = c * (tf - t₀) ^ N / N := by
      rw [integral_const_mul, intercept_power_integral t₀ tf tf (N - 1) horizon.le
        (by linarith)]
      simp only [sub_self, sub_add_cancel, Real.zero_rpow hN.ne', sub_zero]
      ring

private theorem intercept_miss_integral (t₀ tf y₀ v₀ aT t : ℝ) (u : ℝ → ℝ)
    (hi : IntegrableOn u (Icc t₀ t)) :
    interceptZeroEffortMiss t₀ tf y₀ v₀ aT u t =
      y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2 -
        ∫ s in Icc t₀ t, (tf - s) * u s := by
  have hk : IntegrableOn (fun s => (tf - s) * u s) (Icc t₀ t) :=
    hi.continuousOn_mul (continuousOn_const.sub continuousOn_id) isCompact_Icc
  have he : (fun s => (t - s) * u s) =
      fun s => (tf - s) * u s - (tf - t) * u s := by
    funext s
    ring
  unfold interceptZeroEffortMiss interceptDisplacement interceptVelocity
  rw [he, integral_sub hk (hi.const_mul _), integral_const_mul]
  ring

private theorem intercept_miss_formula (t₀ tf y₀ v₀ aT N : ℝ)
    (horizon : t₀ < tf) (hN : 0 < N) (t : ℝ) (ht : t ∈ Ico t₀ tf) :
    interceptZeroEffortMiss t₀ tf y₀ v₀ aT
      (fun s => N * (y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2) *
        (tf - s) ^ (N - 2) / (tf - t₀) ^ N) t =
      (y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2) *
        (tf - t) ^ N / (tf - t₀) ^ N := by
  let z₀ := y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2
  let c := N * z₀ / (tf - t₀) ^ N
  have he : (fun s => N * z₀ * (tf - s) ^ (N - 2) / (tf - t₀) ^ N) =
      fun s => c * (tf - s) ^ (N - 2) := by
    funext s
    dsimp [c]
    ring
  rw [he, intercept_miss_integral _ _ _ _ _ _ _
    ((intercept_command_admissible t₀ tf N c horizon hN).2.2.2 t ht)]
  have hm : (fun s => (tf - s) * (c * (tf - s) ^ (N - 2))) =ᵐ[
      volume.restrict (Icc t₀ t)] (fun s => c * (tf - s) ^ (N - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← mul_assoc, mul_comm (tf - s) c, mul_assoc,
      intercept_power_moment (tf - s) N (by linarith [hs.2, ht.2])]
  rw [integral_congr_ae hm, integral_const_mul,
    intercept_power_integral t₀ tf t (N - 1) ht.1 (by linarith)]
  simp only [sub_add_cancel]
  change z₀ - c * (((tf - t₀) ^ N - (tf - t) ^ N) / N) =
    z₀ * (tf - t) ^ N / (tf - t₀) ^ N
  dsimp [c]
  field_simp [hN.ne', (Real.rpow_pos_of_pos (sub_pos.mpr horizon) N).ne']
  ring

private theorem intercept_integral_derivative (t₀ tf t : ℝ) (u : ℝ → ℝ)
    (ht : t ∈ Ioo t₀ tf) (hi : IntegrableOn u (Icc t₀ t))
    (hc : ContinuousOn u (Iio tf)) :
    HasDerivAt (fun x => ∫ s in Icc t₀ x, u s) (u t) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr hi)
    (hc.stronglyMeasurableAtFilter isOpen_Iio t ht.2)
    (hc.continuousAt (Iio_mem_nhds ht.2))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht.1] with x hx
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hx.le]

private theorem intercept_trajectory_derivatives (t₀ tf y₀ v₀ aT : ℝ) (u : ℝ → ℝ)
    (hc : ContinuousOn u (Iio tf))
    (hi : ∀ t ∈ Ico t₀ tf, IntegrableOn u (Icc t₀ t))
    (t : ℝ) (ht : t ∈ Ioo t₀ tf) :
    HasDerivAt (interceptDisplacement t₀ y₀ v₀ aT u)
      (interceptVelocity t₀ v₀ aT u t) t ∧
    HasDerivAt (interceptVelocity t₀ v₀ aT u) (aT - u t) t ∧
    HasDerivAt (interceptZeroEffortMiss t₀ tf y₀ v₀ aT u) (-(tf - t) * u t) t := by
  have hiu := hi t ⟨ht.1.le, ht.2⟩
  have hU := intercept_integral_derivative t₀ tf t u ht hiu hc
  have hs : IntegrableOn (fun s => s * u s) (Icc t₀ t) :=
    hiu.continuousOn_mul continuousOn_id isCompact_Icc
  have hS := intercept_integral_derivative t₀ tf t (fun s => s * u s) ht hs
    (continuousOn_id.mul hc)
  have hv : HasDerivAt (interceptVelocity t₀ v₀ aT u) (aT - u t) t := by
    change HasDerivAt (fun x => v₀ + aT * (x - t₀) - ∫ s in Icc t₀ x, u s)
      (aT - u t) t
    simpa only [Pi.sub_def, Pi.add_def, id_eq, zero_add, mul_one] using
      ((hasDerivAt_const t v₀).add
      (((hasDerivAt_id t).sub_const t₀).const_mul aT)).sub hU
  have hy : HasDerivAt (interceptDisplacement t₀ y₀ v₀ aT u)
      (interceptVelocity t₀ v₀ aT u t) t := by
    have hd := ((((hasDerivAt_const t y₀).add
      (((hasDerivAt_id t).sub_const t₀).const_mul v₀)).add
      ((((hasDerivAt_id t).sub_const t₀).pow 2).const_mul (1 / 2 * aT))).sub
      ((hasDerivAt_id t).mul hU)).add hS
    have he : HasDerivAt
        (fun x => y₀ + v₀ * (x - t₀) + 1 / 2 * aT * (x - t₀) ^ 2 -
          x * (∫ s in Icc t₀ x, u s) + ∫ s in Icc t₀ x, s * u s)
        (interceptVelocity t₀ v₀ aT u t) t := by
      convert hd using 1
      · rfl
      · dsimp [interceptVelocity]
        ring
    apply he.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    have hix := hi x ⟨hx.1.le, hx.2⟩
    have hsx : IntegrableOn (fun s => s * u s) (Icc t₀ x) :=
      hix.continuousOn_mul continuousOn_id isCompact_Icc
    unfold interceptDisplacement
    have heq : (fun s => (x - s) * u s) = fun s => x * u s - s * u s := by
      funext s
      ring
    rw [heq, integral_sub (hix.const_mul x) hsx, integral_const_mul]
    ring
  refine ⟨hy, hv, ?_⟩
  convert (hy.add (hv.mul ((hasDerivAt_const t tf).sub (hasDerivAt_id t)))).add
    ((((hasDerivAt_const t tf).sub (hasDerivAt_id t)).pow 2).const_mul (1 / 2 * aT))
    using 1
  · rfl
  · dsimp [interceptZeroEffortMiss]
    ring

private theorem intercept_residual_square (x p c w : ℝ) (hx : 0 < x) :
    (w - c * x ^ (p - 2)) ^ 2 / x ^ (p - 3) =
      w ^ 2 / x ^ (p - 3) - 2 * c * x * w + c ^ 2 * x ^ (p - 1) := by
  rw [Real.rpow_sub hx p 2, Real.rpow_sub hx p 3, Real.rpow_sub hx p 1]
  have hxp := (Real.rpow_pos_of_pos hx p).ne'
  norm_num
  field_simp
  ring

private theorem intercept_optimality (t₀ tf N c : ℝ) (horizon : t₀ < tf) (hN : 0 < N)
    (u : ℝ → ℝ) (ha : InterceptAdmissible t₀ tf N u)
    (hm : (∫ t in Icc t₀ tf, (tf - t) * u t) =
      ∫ t in Icc t₀ tf, (tf - t) * (c * (tf - t) ^ (N - 2))) :
    interceptEffort t₀ tf N (fun t => c * (tf - t) ^ (N - 2)) ≤
        interceptEffort t₀ tf N u ∧
      (interceptEffort t₀ tf N u =
        interceptEffort t₀ tf N (fun t => c * (tf - t) ^ (N - 2)) ↔
        u =ᵐ[volume.restrict (Icc t₀ tf)] (fun t => c * (tf - t) ^ (N - 2))) := by
  let μ := volume.restrict (Icc t₀ tf)
  let a : ℝ → ℝ := fun t => c * (tf - t) ^ (N - 2)
  let R : ℝ → ℝ := fun t => (u t - a t) ^ 2 / (tf - t) ^ (N - 3)
  have hp := intercept_power_integrable t₀ tf tf (N - 1) horizon.le (by linarith)
  have hbefore := intercept_ae_before t₀ tf
  have hR : R =ᵐ[μ] (fun t => u t ^ 2 / (tf - t) ^ (N - 3) -
      (2 * c) * ((tf - t) * u t) + c ^ 2 * (tf - t) ^ (N - 1)) := by
    filter_upwards [hbefore] with t ht
    dsimp [R, a]
    rw [intercept_residual_square (tf - t) N c (u t) (sub_pos.mpr ht.2)]
    ring
  have hRi : Integrable R μ := by
    exact ((ha.2.1.sub (ha.2.2.1.const_mul (2 * c))).add
      (hp.const_mul (c ^ 2))).congr hR.symm
  have hRa : (fun t => a t ^ 2 / (tf - t) ^ (N - 3)) =ᵐ[μ]
      (fun t => c ^ 2 * (tf - t) ^ (N - 1)) := by
    filter_upwards [hbefore] with t ht
    exact intercept_power_square (tf - t) N c (sub_pos.mpr ht.2)
  have hcross : (∫ t, (2 * c) * ((tf - t) * u t) ∂μ) =
      2 * ∫ t, a t ^ 2 / (tf - t) ^ (N - 3) ∂μ := by
    rw [integral_const_mul, hm]
    calc
      _ = ∫ t, (2 * c) * ((tf - t) * a t) ∂μ := (integral_const_mul _ _).symm
      _ = 2 * ∫ t, a t ^ 2 / (tf - t) ^ (N - 3) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hbefore] with t ht
        dsimp [a]
        rw [intercept_power_square (tf - t) N c (sub_pos.mpr ht.2),
          ← mul_assoc (tf - t) c, mul_comm (tf - t) c, mul_assoc c (tf - t),
          intercept_power_moment (tf - t) N (sub_pos.mpr ht.2)]
        ring
  have hdiff : (∫ t, R t ∂μ) =
      2 * (interceptEffort t₀ tf N u - interceptEffort t₀ tf N a) := by
    have hadd := integral_add (ha.2.1.sub (ha.2.2.1.const_mul (2 * c)))
      (hp.const_mul (c ^ 2))
    have hsub := integral_sub ha.2.1 (ha.2.2.1.const_mul (2 * c))
    simp only [Pi.sub_apply] at hadd
    rw [integral_congr_ae hR, hadd, hsub, hcross, ← integral_congr_ae hRa]
    unfold interceptEffort
    dsimp [μ]
    ring
  have hnonneg : 0 ≤ᵐ[μ] R := by
    filter_upwards [hbefore] with t ht
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  have hz := integral_eq_zero_iff_of_nonneg_ae hnonneg hRi
  refine ⟨?_, ?_⟩
  · have hpos := integral_nonneg_of_ae hnonneg
    linarith
  · constructor
    · intro hJ
      have he : R =ᵐ[μ] 0 := hz.mp (by rw [hdiff, hJ]; ring)
      filter_upwards [he, hbefore] with t ht htime
      have hden := (Real.rpow_pos_of_pos (sub_pos.mpr htime.2) (N - 3)).ne'
      have hs : (u t - a t) ^ 2 = 0 := (div_eq_zero_iff.mp ht).resolve_right hden
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    · intro he
      have hzero : R =ᵐ[μ] 0 := by
        filter_upwards [he] with t ht
        simp [R, a, ht]
      have hI := hz.mpr hzero
      linarith

private theorem intercept_admissible_three (t₀ tf : ℝ) (u : ℝ → ℝ) :
    InterceptAdmissible t₀ tf 3 u ↔ MemLp u 2 (volume.restrict (Icc t₀ tf)) := by
  constructor
  · intro hu
    apply (memLp_two_iff_integrable_sq hu.1).mpr
    simpa only [IntegrableOn, sub_self, Real.rpow_zero, div_one] using hu.2.1
  · intro hu
    have hi : IntegrableOn u (Icc t₀ tf) :=
      hu.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    refine ⟨hu.aestronglyMeasurable, ?_, ?_, ?_⟩
    · simpa only [IntegrableOn, sub_self, Real.rpow_zero, div_one] using
        (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
    · exact hi.continuousOn_mul (continuousOn_const.sub continuousOn_id) isCompact_Icc
    · intro t ht
      exact hi.mono_set (Icc_subset_Icc le_rfl ht.2.le)

/-- In a planar engagement linearized about the initial line of sight, with constant target
acceleration and fixed nondegenerate horizon `t₀ < tf`, the minimum-effort zero-miss command
is proportional navigation with ratio three. Its unique representative up to almost-everywhere
equality is `3 * z₀ * (tf - t) / (tf - t₀) ^ 3`; before interception its feedback form is
`3 * z(t) / (tf - t) ^ 2`, the ratio `z(t) / (tf - t) ^ 3` is constant, and both miss and
command tend to zero, with bounded command.

More generally, every `N > 0` gives the unique minimum of the weighted effort
`(1 / 2) * ∫ u(t)^2 / (tf - t)^(N - 3)` among zero-miss admissible commands. Its feedback
law is `N * z(t) / (tf - t)^2`, its error dynamics are `z' + N * z / (tf - t) = 0`, and
`z(t)` is proportional to `(tf - t)^N`. For `N > 3`, the terminal weight diverges and the
command tends to zero. The `N = 3` specialization is exactly the ordinary square-integrable
admissible class and unweighted effort.

Integral trajectories accommodate measurable commands. Weighted admissibility requires finite
weighted square integral, integrable terminal miss, and local integrability before `tf`;
it does not impose ordinary square integrability for arbitrary positive `N`. Uniqueness is
almost everywhere, and feedback and differential equations are asserted only before `tf`.

Source: S. He and C.-H. Lee, "Optimality of error dynamics in missile guidance problems",
Journal of Guidance, Control, and Dynamics 41(7), 1624–1633 (2018), Section IV.A,
equations (35)–(39). -/
public theorem minimumEffort_intercept_proportionalNavigation
    (t₀ tf y₀ v₀ aT N : ℝ) (horizon : t₀ < tf) (hN : 0 < N) :
    let z₀ := y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2
    let uN : ℝ → ℝ := fun t => N * z₀ * (tf - t) ^ (N - 2) / (tf - t₀) ^ N
    let y : (ℝ → ℝ) → ℝ → ℝ := interceptDisplacement t₀ y₀ v₀ aT
    let v : ℝ → ℝ := interceptVelocity t₀ v₀ aT uN
    let z : ℝ → ℝ := interceptZeroEffortMiss t₀ tf y₀ v₀ aT uN
    let J : (ℝ → ℝ) → ℝ := interceptEffort t₀ tf N
    InterceptAdmissible t₀ tf N uN ∧
    y uN tf = 0 ∧
    (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u →
      (y u tf = 0 ↔ ∫ t in Icc t₀ tf, (tf - t) * u t = z₀)) ∧
    (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u → y u tf = 0 →
      J uN ≤ J u ∧ (J u = J uN ↔ u =ᵐ[volume.restrict (Icc t₀ tf)] uN)) ∧
    (∀ t ∈ Ioo t₀ tf,
      HasDerivAt (y uN) (v t) t ∧ HasDerivAt v (aT - uN t) t ∧
        HasDerivAt z (-(tf - t) * uN t) t ∧
        HasDerivAt z (-N * z t / (tf - t)) t) ∧
    (∀ t ∈ Ico t₀ tf,
      uN t = N * z t / (tf - t) ^ (2 : ℕ) ∧
        z t = z₀ * ((tf - t) / (tf - t₀)) ^ N ∧
        z t / (tf - t) ^ N = z₀ / (tf - t₀) ^ N) ∧
    Tendsto z (𝓝[<] tf) (𝓝 0) ∧
    (N = 3 →
      (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u ↔
        MemLp u 2 (volume.restrict (Icc t₀ tf))) ∧
      (∀ u : ℝ → ℝ, J u = 1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2) ∧
      (∀ t ∈ Icc t₀ tf, uN t = 3 * z₀ * (tf - t) / (tf - t₀) ^ (3 : ℕ)) ∧
      (∀ t ∈ Ico t₀ tf,
        uN t = 3 * z t / (tf - t) ^ (2 : ℕ) ∧
          z t / (tf - t) ^ (3 : ℕ) = z₀ / (tf - t₀) ^ (3 : ℕ)) ∧
      (∃ B : ℝ, ∀ t ∈ Icc t₀ tf, |uN t| ≤ B) ∧
      Tendsto uN (𝓝[<] tf) (𝓝 0)) ∧
    (3 < N →
      Tendsto (fun t : ℝ => 1 / (tf - t) ^ (N - 3)) (𝓝[<] tf) atTop ∧
        Tendsto uN (𝓝[<] tf) (𝓝 0))
    := by
  dsimp only
  let z₀ := y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2
  let c := N * z₀ / (tf - t₀) ^ N
  let uN : ℝ → ℝ := fun t => N * z₀ * (tf - t) ^ (N - 2) / (tf - t₀) ^ N
  have hu : uN = fun t => c * (tf - t) ^ (N - 2) := by
    funext t
    dsimp [uN, c]
    ring
  have hAd : InterceptAdmissible t₀ tf N uN := by
    rw [hu]
    exact intercept_command_admissible t₀ tf N c horizon hN
  have hmoment : ∫ t in Icc t₀ tf, (tf - t) * uN t = z₀ := by
    rw [hu, intercept_command_moment t₀ tf N c horizon hN]
    dsimp [c]
    field_simp [hN.ne', (Real.rpow_pos_of_pos (sub_pos.mpr horizon) N).ne']
  have hzero : interceptDisplacement t₀ y₀ v₀ aT uN tf = 0 :=
    (intercept_constraint t₀ tf y₀ v₀ aT uN).mpr hmoment
  refine ⟨hAd, hzero, fun u _ => intercept_constraint t₀ tf y₀ v₀ aT u, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro u ha hmiss
    have hm := (intercept_constraint t₀ tf y₀ v₀ aT u).mp hmiss
    change (∫ t in Icc t₀ tf, (tf - t) * u t) = z₀ at hm
    rw [← hmoment] at hm
    rw [hu] at hm
    change interceptEffort t₀ tf N uN ≤ interceptEffort t₀ tf N u ∧
      (interceptEffort t₀ tf N u = interceptEffort t₀ tf N uN ↔
        u =ᵐ[volume.restrict (Icc t₀ tf)] uN)
    rw [hu]
    exact intercept_optimality t₀ tf N c horizon hN u ha hm
  · intro t ht
    have hc : ContinuousOn uN (Iio tf) := by
      rw [hu]
      apply continuousOn_const.mul
      apply (continuousOn_const.sub continuousOn_id).rpow_const
      intro s hs
      exact Or.inl (sub_pos.mpr hs).ne'
    have hd := intercept_trajectory_derivatives t₀ tf y₀ v₀ aT uN hc
      hAd.2.2.2 t ht
    have hz := intercept_miss_formula t₀ tf y₀ v₀ aT N horizon hN t ⟨ht.1.le, ht.2⟩
    refine ⟨hd.1, hd.2.1, hd.2.2, ?_⟩
    convert hd.2.2 using 1
    rw [hz]
    change -N * (z₀ * (tf - t) ^ N / (tf - t₀) ^ N) / (tf - t) =
      -(tf - t) * (N * z₀ * (tf - t) ^ (N - 2) / (tf - t₀) ^ N)
    rw [Real.rpow_sub (sub_pos.mpr ht.2) N 2]
    norm_num
    field_simp [(sub_pos.mpr ht.2).ne']
    ring
  · intro t ht
    have hz := intercept_miss_formula t₀ tf y₀ v₀ aT N horizon hN t ht
    change interceptZeroEffortMiss t₀ tf y₀ v₀ aT uN t =
      z₀ * (tf - t) ^ N / (tf - t₀) ^ N at hz
    have hx : 0 < tf - t := sub_pos.mpr ht.2
    have hH : 0 < tf - t₀ := sub_pos.mpr horizon
    refine ⟨?_, ?_, ?_⟩
    · rw [hz]
      rw [Real.rpow_sub hx N 2]
      norm_num
      ring
    · rw [hz, Real.div_rpow hx.le hH.le]
      ring
    · rw [hz]
      field_simp [(Real.rpow_pos_of_pos hx N).ne']
      dsimp [z₀]
      ring
  · have hlim : Tendsto (fun t : ℝ =>
        z₀ * (tf - t) ^ N / (tf - t₀) ^ N) (𝓝[<] tf) (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ => tf - t) (𝓝[<] tf) (𝓝 0) := by
        simpa only [Pi.sub_def, sub_self] using ((continuous_const.sub continuous_id :
          Continuous (fun t : ℝ => tf - t)).tendsto tf).mono_left nhdsWithin_le_nhds
      have hp := hsub.rpow_const (Or.inr hN.le)
      simpa [Real.zero_rpow hN.ne'] using
        ((tendsto_const_nhds (x := z₀)).mul hp).div_const ((tf - t₀) ^ N)
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT horizon] with t ht
    exact (intercept_miss_formula t₀ tf y₀ v₀ aT N horizon hN t
      ⟨ht.1.le, ht.2⟩).symm
  · intro hthree
    subst N
    have hlinear : ∀ t : ℝ, uN t = (3 * z₀ / (tf - t₀) ^ (3 : ℕ)) * (tf - t) := by
      intro t
      dsimp [uN]
      norm_num
      ring
    refine ⟨fun u => intercept_admissible_three t₀ tf u, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      simp only [interceptEffort, sub_self, Real.rpow_zero, div_one]
    · intro t _
      norm_num
    · intro t ht
      have hz := intercept_miss_formula t₀ tf y₀ v₀ aT 3 horizon (by norm_num) t ht
      rw [hz]
      norm_num
      constructor <;> field_simp [(sub_pos.mpr ht.2).ne']
    · refine ⟨|3 * z₀ / (tf - t₀) ^ (3 : ℕ)| * (tf - t₀), ?_⟩
      intro t ht
      change |uN t| ≤ _
      rw [hlinear, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) (abs_nonneg _)
    · change Tendsto uN (𝓝[<] tf) (𝓝 0)
      have hsub : Tendsto (fun t : ℝ => tf - t) (𝓝[<] tf) (𝓝 0) := by
        simpa only [Pi.sub_def, sub_self] using ((continuous_const.sub continuous_id :
          Continuous (fun t : ℝ => tf - t)).tendsto tf).mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := 3 * z₀ / (tf - t₀) ^ (3 : ℕ))).mul hsub |>.congr
          (fun t => (hlinear t).symm)
  · intro hlarge
    have hsub : Tendsto (fun t : ℝ => tf - t) (𝓝[<] tf) (𝓝 0) := by
      simpa only [Pi.sub_def, sub_self] using ((continuous_const.sub continuous_id :
        Continuous (fun t : ℝ => tf - t)).tendsto tf).mono_left nhdsWithin_le_nhds
    have hsubGT : Tendsto (fun t : ℝ => tf - t) (𝓝[<] tf) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hsub, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
    refine ⟨?_, ?_⟩
    · have hp := (tendsto_rpow_neg_nhdsGT_zero (by linarith : -(N - 3) < 0)).comp hsubGT
      apply hp.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change (tf - t) ^ (-(N - 3)) = 1 / (tf - t) ^ (N - 3)
      rw [Real.rpow_neg (sub_pos.mpr ht).le, one_div]
    · change Tendsto uN (𝓝[<] tf) (𝓝 0)
      rw [hu]
      have hp := hsub.rpow_const (Or.inr (by linarith : 0 ≤ N - 2))
      simpa only [Real.zero_rpow (by linarith : N - 2 ≠ 0), mul_zero] using
        (tendsto_const_nhds (x := c)).mul hp

end WantedExt.Physics
