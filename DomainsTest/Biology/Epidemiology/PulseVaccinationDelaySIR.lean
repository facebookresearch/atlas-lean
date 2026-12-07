/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the SIR model with pulse vaccination and distributed delay

* `pA`: `μ = 2`, `R₀ = 7`, `h = (log 3)/2`, the uniform kernel `2 / log 3`, `θ = 1/3` and
  `τ = log 2`, so that `e^{-μτ} = 1/4` and `e^{-μh} = 1/3`. It satisfies the standing assumptions,
  `R* = 63/10`, `R_* = 7/5`, `θ* = 18`, `τ_* = (log (19/18))/2`, `θ_* = 1/2`,
  `τ^* = (log (8/5))/2`, `h_* = (log (21/5))/2`, and `S̃ₑ` is `4/5` half way through the first
  period and `9/10` at the pulse time `τ`. `(S̃ₑ, 0)` (with the constant history `S̃ₑ(0)`) is a
  solution.
* `pI`: `μ = 1/2`, `R₀ = 4`, `h = 2` and the kernel `f(s) = s`; the incidence of
  `S(u) = e^{-u/2}`, `I(u) = u + 3` at `t = 0` is `4 ∫₀² s (3 - s) ds = 40/3`.
* `pE`: `μ = 1/2`, `R₀ = 4`, `h = 2`, `f = 1`, `θ = 0`, `τ = 3`; the constant pair
  `S = 1 / (4 L)`, `I = (1 - S)/2` with `L = ∫₀² e^{-s/2} ds` is a solution with positive
  incidence (an endemic equilibrium without pulses).
* Changing the history of that constant solution at the single time `-1` (in `S` or in `I`)
  breaks continuity, so the changed pairs are not solutions.
* Parameter sets, each changing one or two parameters of `pA`, that violate a standing
  assumption, and `pA` with `R₀ = 1`, the boundary case of Corollary 1, which satisfies them.
* `pY`: `μ = R₀ = 0`, `h = 1`, `f = 1`, `θ = 1/2`, `τ = 1`, so that `S' = 0` and `I' = -I`:
  `(0, e^{-t})` is a solution (the infected do not jump at the pulses); with the bump
  `max 0 (t (1 - t))`, `(bump, 0)` fails only the susceptible equation and `(0, bump)` only the
  infected equation, each only on the first period `(0, 1)`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Analysis.ODE.ImpulsiveLinear (periodicSolution fixedPoint)
open Domains.Biology.Epidemiology.PulseVaccinationDelaySIR

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIR

private theorem log_two_pos' : 0 < log 2 := log_pos (by norm_num)
private theorem log_three_pos' : 0 < log 3 := log_pos (by norm_num)

private theorem exp_neg_two_log_two : exp (-2 * log 2) = 1 / 4 := by
  rw [show -2 * log 2 = log ((2 : ℝ) ^ (-2 : ℤ)) by rw [Real.log_zpow]; push_cast; ring,
    exp_log (by positivity)]
  norm_num

private theorem exp_two_log_two : exp (2 * log 2) = 4 := by
  rw [show 2 * log 2 = log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    exp_log (by positivity)]
  norm_num

private theorem exp_neg_log_three : exp (-2 * (log 3 / 2)) = 1 / 3 := by
  rw [show -2 * (log 3 / 2) = log ((3 : ℝ)⁻¹) by rw [Real.log_inv]; ring, exp_log (by positivity)]
  norm_num

private theorem exp_neg_half_log_two : exp (-2 * (log 2 / 2)) = 1 / 2 := by
  rw [show -2 * (log 2 / 2) = log ((2 : ℝ)⁻¹) by rw [Real.log_inv]; ring, exp_log (by positivity)]
  norm_num

/-- `μ = 2`, `R₀ = 7`, `h = (log 3)/2`, the uniform kernel, `θ = 1/3`, `τ = log 2`. -/
noncomputable def pA : Params where
  μ := 2
  R₀ := 7
  h := log 3 / 2
  f := fun _ => 2 / log 3
  θ := 1 / 3
  τ := log 2

theorem pA_admissible : pA.Admissible where
  μ_pos := by norm_num [pA]
  R₀_pos := by norm_num [pA]
  h_pos := by simp only [pA]; exact div_pos log_three_pos' two_pos
  θ_pos := by norm_num [pA]
  θ_lt_one := by norm_num [pA]
  τ_pos := log_two_pos'
  kernel := by
    refine ⟨fun _ _ => by simp only [pA]; exact div_nonneg two_pos.le log_three_pos'.le,
      intervalIntegrable_const, ?_⟩
    simp only [pA, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [log_three_pos'.ne']
    ring

theorem pA_eradicationNumber : pA.eradicationNumber = 63 / 10 := by
  simp only [Params.eradicationNumber, pA]
  rw [exp_neg_two_log_two]; norm_num

theorem pA_persistenceNumber : pA.persistenceNumber = 7 / 5 := by
  rw [Params.persistenceNumber, pA_eradicationNumber]
  simp only [pA]
  rw [exp_neg_log_three]; norm_num

theorem pA_eradicationFraction : pA.eradicationFraction = 18 := by
  simp only [Params.eradicationFraction, pA]
  rw [exp_two_log_two]; norm_num

theorem pA_eradicationPeriod : pA.eradicationPeriod = log (19 / 18) / 2 := by
  simp only [Params.eradicationPeriod, pA]
  norm_num; ring

theorem pA_endemicFraction : pA.endemicFraction = 1 / 2 := by
  simp only [Params.endemicFraction, pA]
  rw [exp_neg_log_three, exp_two_log_two]; norm_num

theorem pA_endemicPeriod : pA.endemicPeriod = log (8 / 5) / 2 := by
  simp only [Params.endemicPeriod, pA]
  rw [exp_neg_log_three]; norm_num; ring

theorem pA_endemicDelay : pA.endemicDelay = log (21 / 5) / 2 := by
  simp only [Params.endemicDelay, pA]
  rw [exp_neg_two_log_two]; norm_num; ring

private theorem pA_fixedPoint : fixedPoint 2 2 (1 / 3) (log 2) = 3 / 5 := by
  rw [fixedPoint, exp_neg_two_log_two]; norm_num

/-- Half way through a period, `S̃ₑ = 1 - (1/3)/(5/6) · (1/2) = 4/5`. -/
theorem pA_periodicSusceptible_half : pA.periodicSusceptible (log 2 / 2) = 4 / 5 := by
  have hτ := log_two_pos'
  have h : ⌈log 2 / 2 / log 2⌉ = 1 := by
    rw [show log 2 / 2 / log 2 = 1 / 2 by field_simp, Int.ceil_eq_iff]
    norm_num
  simp only [Params.periodicSusceptible, pA, periodicSolution]
  rw [h, pA_fixedPoint]
  push_cast
  rw [show log 2 / 2 - ((1 : ℝ) - 1) * log 2 = log 2 / 2 by ring, exp_neg_half_log_two]
  norm_num

/-- At the pulse time `τ`, `S̃ₑ = 1 + (3/5 - 1)/4 = 9/10`. -/
theorem pA_periodicSusceptible_period : pA.periodicSusceptible (log 2) = 9 / 10 := by
  have hτ := log_two_pos'
  have h : ⌈log 2 / log 2⌉ = 1 := by rw [div_self hτ.ne']; norm_num
  simp only [Params.periodicSusceptible, pA, periodicSolution]
  rw [h, pA_fixedPoint]
  push_cast
  rw [show log 2 - ((1 : ℝ) - 1) * log 2 = log 2 by ring, exp_neg_two_log_two]
  norm_num

/-- The infection-free periodic solution of `pA`, with the constant history `S̃ₑ(0)`. -/
theorem pA_isSolution_infectionFree :
    pA.IsSolution (fun t => periodicSolution 2 2 (1 / 3) (log 2) (max t 0)) (fun _ => 0) := by
  have hτ := log_two_pos'
  have hu := MathlibExt.Analysis.ODE.ImpulsiveLinear.isSolution_periodicSolution
    (a := 2) (b := 2) (θ := 1 / 3) two_pos hτ (by norm_num)
  have heq : ∀ x, 0 < x → (fun t => periodicSolution 2 2 (1 / 3) (log 2) (max t 0)) =ᶠ[𝓝 x]
      periodicSolution 2 2 (1 / 3) (log 2) := fun x hx => by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp [max_eq_left (le_of_lt (mem_Ioi.mp ht))]
  have hinc : ∀ S t, pA.incidence S (fun _ => 0) t = 0 := fun S t => by simp [Params.incidence]
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k t ht => ?_, fun k t ht => ?_, ?_, continuousOn_const⟩
  · have hpos : 0 < ((k : ℝ) + 1) * log 2 := mul_pos (by positivity) hτ
    refine (hu.pulsed.left k).congr_of_eventuallyEq
      ((heq _ hpos).filter_mono nhdsWithin_le_nhds) ?_
    simp [max_eq_left hpos.le]
  · have hk0 : 0 ≤ (k : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg k) hτ.le
    simp only [pA, max_eq_left hk0]
    refine (hu.pulsed.jump k).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [max_eq_left (hk0.trans (le_of_lt (mem_Ioi.mp ht)))]
  · have htpos : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hτ.le) ht.1
    rw [hinc, sub_zero]
    refine ((hu.hasDerivAt k t ht).congr_of_eventuallyEq (heq t htpos)).congr_deriv ?_
    simp [pA, max_eq_left htpos.le]
  · rw [hinc, sub_zero]; exact hasDerivAt_const t 0
  · refine (continuousOn_const (c := periodicSolution 2 2 (1 / 3) (log 2) 0)).congr
      fun t ht => ?_
    simp [max_eq_right ht.2]

/-- `μ = 1/2`, `R₀ = 4`, `h = 2`, the kernel `f(s) = s`, `θ = 1/5`, `τ = 3`. -/
noncomputable def pI : Params where
  μ := 1 / 2
  R₀ := 4
  h := 2
  f := fun s => s
  θ := 1 / 5
  τ := 3

/-- The incidence of `S(u) = e^{-u/2}`, `I(u) = u + 3` at `t = 0` is `4 ∫₀² s (3 - s) ds = 40/3`. -/
theorem pI_incidence :
    pI.incidence (fun u => exp (-(1 / 2) * u)) (fun u => u + 3) 0 = 40 / 3 := by
  have h : ∀ s : ℝ, s * exp (-(1 / 2) * (0 - s)) * ((0 - s) + 3) * exp (-(1 / 2) * s) =
      3 * s - s ^ 2 := fun s => by
    rw [show s * exp (-(1 / 2) * (0 - s)) * ((0 - s) + 3) * exp (-(1 / 2) * s) =
      s * (3 - s) * (exp (-(1 / 2) * (0 - s)) * exp (-(1 / 2) * s)) by ring, ← exp_add]
    rw [show -(1 / 2) * (0 - s) + -(1 / 2) * s = 0 by ring, exp_zero]; ring
  simp only [Params.incidence, pI]
  simp_rw [h]
  rw [intervalIntegral.integral_sub (f := fun s => 3 * s) (g := fun s => s ^ 2)
      ((by fun_prop : Continuous fun s : ℝ => 3 * s).intervalIntegrable 0 2)
      ((by fun_prop : Continuous fun s : ℝ => s ^ 2).intervalIntegrable 0 2),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

/-- `μ = 1/2`, `R₀ = 4`, `h = 2`, `f = 1`, no pulses (`θ = 0`), `τ = 3`. -/
noncomputable def pE : Params where
  μ := 1 / 2
  R₀ := 4
  h := 2
  f := fun _ => 1
  θ := 0
  τ := 3

/-- `L = ∫₀² e^{-s/2} ds`. -/
noncomputable def L : ℝ := ∫ s in (0 : ℝ)..2, exp (-(1 / 2) * s)

private theorem L_eq : L = 2 - 2 * exp (-1) := by
  rw [L, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -2 * exp (-(1 / 2) * s))
    (fun x _ => by
      have := (((hasDerivAt_id' x).const_mul (-(1 / 2 : ℝ))).exp).const_mul (-2 : ℝ)
      convert this using 1; ring)
    ((by fun_prop : Continuous fun s => exp (-(1 / 2) * s)).intervalIntegrable _ _)]
  norm_num; ring

private theorem exp_neg_one_lt_half : exp (-1) < 1 / 2 := by
  have h1 := add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  have h2 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  nlinarith [exp_pos (-1 : ℝ)]

private theorem L_pos : 0 < L := by rw [L_eq]; linarith [exp_neg_one_lt_half]

/-- The susceptible fraction of the constant solution of `pE`. -/
noncomputable def Sstar : ℝ := 1 / (4 * L)

/-- The infected fraction of the constant solution of `pE`. -/
noncomputable def Istar : ℝ := (1 - Sstar) / 2

private theorem pE_incidence (t : ℝ) :
    pE.incidence (fun _ => Sstar) (fun _ => Istar) t = Istar := by
  have hL := L_pos
  simp only [Params.incidence, pE, one_mul]
  have : ∀ s : ℝ, Sstar * Istar * exp (-(1 / 2) * s) = Sstar * Istar * exp (-(1 / 2) * s) :=
    fun _ => rfl
  rw [intervalIntegral.integral_const_mul, ← L, Sstar]
  field_simp

/-- The constant pair `(1 / (4 L), (1 - 1 / (4 L))/2)` solves the model `pE`: its incidence is
`4 S I L = I`. -/
theorem pE_isSolution : pE.IsSolution (fun _ => Sstar) (fun _ => Istar) := by
  refine ⟨⟨fun k => continuousWithinAt_const, fun k => ?_⟩, fun k t _ => ?_, fun k t _ => ?_,
    continuousOn_const, continuousOn_const⟩
  · simp only [pE, sub_zero, one_mul]; exact tendsto_const_nhds
  · refine (hasDerivAt_const t Sstar).congr_deriv ?_
    rw [pE_incidence]; simp only [pE, Istar]; ring
  · refine (hasDerivAt_const t Istar).congr_deriv ?_
    rw [pE_incidence]; ring

/-- The incidence of the constant solution of `pE` is positive. -/
theorem pE_incidence_pos : 0 < pE.incidence (fun _ => Sstar) (fun _ => Istar) 0 := by
  rw [pE_incidence, Istar, Sstar]
  have hL : 1 / 2 < L := by rw [L_eq]; linarith [exp_neg_one_lt_half]
  have : 1 / (4 * L) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

/-- Changing the infected history of the constant solution of `pE` at the single time `-1` keeps
every derivative but breaks the continuity of `I` on `[-h, ∞)`. -/
theorem pE_not_isSolution_I_point :
    ¬ pE.IsSolution (fun _ => Sstar) (fun t => if t = -1 then 0 else Istar) := by
  intro h
  have hI : 0 < Istar := by
    have := pE_incidence_pos; rwa [pE_incidence] at this
  have hc : ContinuousAt (fun t : ℝ => if t = -1 then 0 else Istar) (-1) :=
    h.continuousOn_I.continuousAt (Ici_mem_nhds (by simp only [pE]; norm_num))
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-1 : ℝ)}ᶜ))
  have hev : (fun t : ℝ => if t = -1 then (0 : ℝ) else Istar) =ᶠ[𝓝[≠] (-1)] fun _ => Istar := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [show t ≠ -1 from ht]
  have := tendsto_nhds_unique (h1.congr' hev) tendsto_const_nhds
  have h0 : (if (-1 : ℝ) = -1 then (0 : ℝ) else Istar) = 0 := by simp
  rw [h0] at this
  linarith

/-- Changing the susceptible history of the constant solution of `pE` at the single time `-1`
breaks the continuity of `S` on `[-h, 0]`. -/
theorem pE_not_isSolution_S_point :
    ¬ pE.IsSolution (fun t => if t = -1 then 0 else Sstar) (fun _ => Istar) := by
  intro h
  have hS : 0 < Sstar := by rw [Sstar]; have := L_pos; positivity
  have hc : ContinuousAt (fun t : ℝ => if t = -1 then 0 else Sstar) (-1) :=
    h.continuousOn_S.continuousAt (Icc_mem_nhds (by simp only [pE]; norm_num) (by norm_num))
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-1 : ℝ)}ᶜ))
  have hev : (fun t : ℝ => if t = -1 then (0 : ℝ) else Sstar) =ᶠ[𝓝[≠] (-1)] fun _ => Sstar := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [show t ≠ -1 from ht]
  have := tendsto_nhds_unique (h1.congr' hev) tendsto_const_nhds
  have h0 : (if (-1 : ℝ) = -1 then (0 : ℝ) else Sstar) = 0 := by simp
  rw [h0] at this
  linarith

/-! ### Parameter sets that violate a standing assumption -/

theorem not_admissible_μ : ¬ ({ pA with μ := 0 } : Params).Admissible := fun h => by
  have := h.μ_pos; norm_num at this

theorem not_admissible_R₀ : ¬ ({ pA with R₀ := 0 } : Params).Admissible := fun h => by
  have := h.R₀_pos; norm_num at this

/-- `h = -1` (with `f = -1`) violates `h > 0`. -/
theorem not_admissible_h : ¬ ({ pA with h := -1, f := fun _ => -1 } : Params).Admissible :=
  fun h => by have := h.h_pos; norm_num at this

theorem not_admissible_θ_pos : ¬ ({ pA with θ := 0 } : Params).Admissible := fun h => by
  have := h.θ_pos; norm_num at this

theorem not_admissible_θ_lt_one : ¬ ({ pA with θ := 1 } : Params).Admissible := fun h => by
  have := h.θ_lt_one; norm_num at this

theorem not_admissible_τ : ¬ ({ pA with τ := 0 } : Params).Admissible := fun h => by
  have := h.τ_pos; norm_num at this

/-- The constant kernel `1` has mass `(log 3)/2 ≠ 1` on `[0, (log 3)/2]`. -/
theorem not_admissible_kernel : ¬ ({ pA with f := fun _ => 1 } : Params).Admissible := fun h => by
  have := h.kernel.integral_eq_one
  simp only [pA, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
  have h3 : log 3 < 2 := by
    have := log_lt_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num) (by norm_num)
    linarith
  linarith


/-- `pA` with `R₀ = 1`, the boundary case of Corollary 1, satisfies the standing assumptions. -/
theorem pA_R₀_one_admissible : ({ pA with R₀ := 1 } : Params).Admissible where
  μ_pos := pA_admissible.μ_pos
  R₀_pos := one_pos
  h_pos := pA_admissible.h_pos
  θ_pos := pA_admissible.θ_pos
  θ_lt_one := pA_admissible.θ_lt_one
  τ_pos := pA_admissible.τ_pos
  kernel := pA_admissible.kernel

/-- `μ = 0`, `R₀ = 0`, `h = 1`, `f = 1`, `θ = 1/2`, `τ = 1`: the equations decouple into `S' = 0`
and `I' = -I`. -/
noncomputable def pY : Params where
  μ := 0
  R₀ := 0
  h := 1
  f := fun _ => 1
  θ := 1 / 2
  τ := 1

private theorem pY_incidence (S I : ℝ → ℝ) (t : ℝ) : pY.incidence S I t = 0 := by
  simp [Params.incidence, pY]

/-- `(0, e^{-t})` solves `pY`: the infected do not jump at the pulses. -/
theorem pY_isSolution_exp : pY.IsSolution (fun _ => 0) (fun t => exp (-t)) := by
  refine ⟨⟨fun k => continuousWithinAt_const, fun k => ?_⟩, fun k t _ => ?_, fun k t _ => ?_,
    continuousOn_const, (by fun_prop : Continuous fun t : ℝ => exp (-t)).continuousOn⟩
  · rw [mul_zero]; exact tendsto_const_nhds
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by rw [pY_incidence]; simp [pY])
  · exact (hasDerivAt_neg t).exp.congr_deriv (by rw [pY_incidence]; ring)

/-- The bump `max 0 (t (1 - t))`, positive on `(0, 1)` and `0` elsewhere. -/
noncomputable def bump (t : ℝ) : ℝ := max 0 (t * (1 - t))

private theorem hasDerivAt_bump_quarter : HasDerivAt bump (1 / 2) (1 / 4) := by
  have hd := (hasDerivAt_id' (1 / 4 : ℝ)).mul ((hasDerivAt_id' (1 / 4 : ℝ)).const_sub 1)
  have hev : bump =ᶠ[𝓝 (1 / 4)] fun y => y * (1 - y) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (1 / 4 : ℝ) < 1 by norm_num)] with s hs
    rw [bump]
    exact max_eq_right (mul_nonneg hs.1.le (by linarith [hs.2]))
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by norm_num)

private theorem quarter_mem :
    (1 / 4 : ℝ) ∈ Ioo (((0 : ℕ) : ℝ) * pY.τ) ((((0 : ℕ) : ℝ) + 1) * pY.τ) := by
  simp only [pY, CharP.cast_eq_zero, zero_mul, zero_add, one_mul]; constructor <;> norm_num

/-- `(bump, 0)` fails only the susceptible equation, and only on the first period `(0, 1)`:
`S'(1/4) = 1/2`, while the model asks for `0`. -/
theorem pY_not_isSolution_bump_S : ¬ pY.IsSolution bump (fun _ => 0) := by
  intro h
  have := (h.hasDerivAt_S 0 _ quarter_mem).unique hasDerivAt_bump_quarter
  rw [pY_incidence] at this
  norm_num [pY] at this

/-- `(0, bump)` fails only the infected equation, and only on the first period `(0, 1)`:
`I'(1/4) = 1/2`, while the model asks for `-I(1/4) = -3/16`. -/
theorem pY_not_isSolution_bump_I : ¬ pY.IsSolution (fun _ => 0) bump := by
  intro h
  have := (h.hasDerivAt_I 0 _ quarter_mem).unique hasDerivAt_bump_quarter
  rw [pY_incidence, bump] at this
  norm_num at this

end DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIR
