/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DistributedDelayLinear
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for linear equations with a distributed delay

* The constant `1/4` is a delay kernel on `[0, 4]`; the constant `1/2` (mass `2`), the line
  `5/4 - s/2` (negative at `4`) and the constant `1/4` changed to `-1` at either end of `[0, 4]`
  are not.
* With the kernel `1/2` on `[0, 4]` (mass `2`): the constant `1` solves
  `y' = -6 y + 3 ∫₀⁴ y(t - s)/2 ds` but not `y' = -3 y + 6 ∫₀⁴ y(t - s)/2 ds`; `e^{-t}` solves
  `y' = -2 y + (2 / (e⁴ - 1)) ∫₀⁴ y(t - s)/2 ds`, because
  `∫₀⁴ e^{-(t - s)}/2 ds = e^{-t}(e⁴ - 1)/2`, and not `y' = -5 y + 2 ∫₀⁴ y(t - s)/2 ds`.
* The constant `1` changed to `5` at `t = 0` is not continuous, so it is not a solution.
* The trivial solution of `y' = -6 y + 3 ∫₀⁴ y(t - s)/2 ds` is not globally asymptotically
  stable: the constant `1` is a solution.
* The ramp `s/2`, which vanishes at `0`, is a delay kernel on `[0, 2]`.
* With `a₂ = 0`, `e^{-2 max(t, 0)}`, which has a corner at `0`, solves `y' = -2 y`; the constant `1`
  changed to `5` at the past time `-1` satisfies the equation at every `t > 0` but is not
  continuous, so it is not a solution.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Analysis.ODE.DistributedDelayLinear

namespace MathlibExtTest.Analysis.ODE.DistributedDelayLinear

/-- The constant `1/4` is a delay kernel on `[0, 4]`. -/
theorem isDelayKernel_quarter : IsDelayKernel 4 (fun _ => 1 / 4) :=
  ⟨fun _ _ => by norm_num, intervalIntegrable_const, by simp⟩

/-- The constant `1/2` has mass `2` on `[0, 4]`. -/
theorem not_isDelayKernel_half : ¬ IsDelayKernel 4 (fun _ => 1 / 2) := by
  intro h
  have := h.integral_eq_one
  norm_num at this

/-- `5/4 - s/2` is negative at `4`. -/
theorem not_isDelayKernel_line : ¬ IsDelayKernel 4 (fun s => 5 / 4 - s / 2) := by
  intro h
  have := h.nonneg 4 ⟨by norm_num, le_rfl⟩
  norm_num at this

/-- The constant `1/4` changed to `-1` at the right end `4` is negative there. -/
theorem not_isDelayKernel_right : ¬ IsDelayKernel 4 (fun s => if s = 4 then -1 else 1 / 4) := by
  intro h
  have := h.nonneg 4 ⟨by norm_num, le_rfl⟩
  norm_num at this

/-- The constant `1/4` changed to `-1` at the left end `0` is negative there. -/
theorem not_isDelayKernel_left : ¬ IsDelayKernel 4 (fun s => if s = 0 then -1 else 1 / 4) := by
  intro h
  have := h.nonneg 0 ⟨le_rfl, by norm_num⟩
  norm_num at this

/-- The constant `1` solves `y' = -6 y + 3 ∫₀⁴ y(t - s)/2 ds`. -/
theorem isSolution_const : IsSolution 6 3 4 (fun _ => 1 / 2) (fun _ => 1) := by
  refine ⟨continuous_const, fun t _ => (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_⟩
  simp; norm_num

/-- The constant `1` does not solve `y' = -3 y + 6 ∫₀⁴ y(t - s)/2 ds`. -/
theorem not_isSolution_const : ¬ IsSolution 3 6 4 (fun _ => 1 / 2) (fun _ => 1) := by
  intro h
  have := (h.2 1 one_pos).unique (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  simp at this; norm_num at this

private theorem integral_exp_shift (t : ℝ) :
    ∫ s in (0 : ℝ)..4, 1 / 2 * exp (-(t - s)) = exp (-t) * (exp 4 - 1) / 2 := by
  have : ∀ s : ℝ, 1 / 2 * exp (-(t - s)) = exp (-t) / 2 * exp s := fun s => by
    rw [show -(t - s) = -t + s by ring, exp_add]; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, integral_exp, exp_zero]
  ring

/-- The constant `1` changed to `5` at `t = 0` is not continuous at `0`, so it is not a solution of
`y' = -6 y + 3 ∫₀⁴ y(t - s)/2 ds`. -/
theorem not_isSolution_jump :
    ¬ IsSolution 6 3 4 (fun _ => 1 / 2) (fun t => if t = 0 then 5 else 1) := by
  intro h
  have h1 := (h.1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hev : (fun t : ℝ => if t = 0 then (5 : ℝ) else 1) =ᶠ[𝓝[≠] 0] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [show t ≠ 0 from ht]
  have := tendsto_nhds_unique (h1.congr' hev) tendsto_const_nhds
  norm_num at this

/-- `e^{-t}` solves `y' = -2 y + (2 / (e⁴ - 1)) ∫₀⁴ y(t - s)/2 ds`. -/
theorem isSolution_exp :
    IsSolution 2 (2 / (exp 4 - 1)) 4 (fun _ => 1 / 2) (fun t => exp (-t)) := by
  have he : exp 4 - 1 ≠ 0 := by
    have := add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num); linarith
  refine ⟨by fun_prop, fun t _ => ?_⟩
  have hd : HasDerivAt (fun t => exp (-t)) (exp (-t) * (-1)) t := (hasDerivAt_neg t).exp
  refine hd.congr_deriv ?_
  rw [integral_exp_shift]
  field_simp
  ring

/-- `e^{-t}` does not solve `y' = -5 y + 2 ∫₀⁴ y(t - s)/2 ds`, since `e⁴ ≠ 5`. -/
theorem not_isSolution_exp : ¬ IsSolution 5 2 4 (fun _ => 1 / 2) (fun t => exp (-t)) := by
  intro h
  have h1 := (h.2 1 one_pos).unique ((hasDerivAt_neg (1 : ℝ)).exp)
  rw [integral_exp_shift] at h1
  have h4 := add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num)
  have hpos := exp_pos (-1 : ℝ)
  nlinarith

/-- The trivial solution of `y' = -6 y + 3 ∫₀⁴ y(t - s)/2 ds` is not globally asymptotically
stable: the constant `1` is a solution that does not tend to `0`. -/
theorem not_isGloballyAsymptoticallyStable :
    ¬ IsGloballyAsymptoticallyStable 6 3 4 (fun _ => 1 / 2) := by
  intro h
  have := tendsto_nhds_unique (h.2 _ isSolution_const) tendsto_const_nhds
  norm_num at this


/-- The ramp `s/2` vanishes at `0` and is a delay kernel on `[0, 2]`. -/
theorem isDelayKernel_ramp : IsDelayKernel 2 (fun s => s / 2) :=
  ⟨fun _ hs => div_nonneg hs.1 two_pos.le, (continuous_id.div_const 2).intervalIntegrable _ _,
    by rw [intervalIntegral.integral_div, integral_id]; norm_num⟩

/-- With `a₂ = 0`, `e^{-2 max(t, 0)}`, constant before `0` with a corner at `0`, solves
`y' = -2 y` at every `t > 0`: no derivative is asked at `t = 0`. -/
theorem isSolution_corner :
    IsSolution 2 0 4 (fun _ => 1 / 2) (fun t => exp (-2 * max t 0)) := by
  refine ⟨by fun_prop, fun t ht => ?_⟩
  have hev : (fun t => exp (-2 * max t 0)) =ᶠ[𝓝 t] fun t => exp (-2 * t) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [max_eq_left (le_of_lt hs)]
  have hd : HasDerivAt (fun t => exp (-2 * t)) (exp (-2 * t) * (-2 * 1)) t :=
    ((hasDerivAt_id t).const_mul (-2)).exp
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [max_eq_left ht.le]; ring

/-- The constant `1` changed to `5` at the single past time `-1` satisfies
`y' = -6 y + 3 ∫₀⁴ y(t - s)/2 ds` at every `t > 0`, but its history is not continuous, so it is
not a solution. -/
theorem not_isSolution_historyJump :
    ¬ IsSolution 6 3 4 (fun _ => 1 / 2) (fun t => if t = -1 then 5 else 1) := by
  intro h
  have h1 := (h.1.tendsto (-1)).mono_left (nhdsWithin_le_nhds (s := {(-1 : ℝ)}ᶜ))
  have hev : (fun t : ℝ => if t = -1 then (5 : ℝ) else 1) =ᶠ[𝓝[≠] (-1)] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [show t ≠ -1 from ht]
  have := tendsto_nhds_unique (h1.congr' hev) tendsto_const_nhds
  norm_num at this

end MathlibExtTest.Analysis.ODE.DistributedDelayLinear
