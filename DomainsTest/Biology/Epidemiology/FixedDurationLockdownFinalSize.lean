/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize
public import Domains.Biology.Epidemiology.SIRExistence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Tests for the SIR model under a fixed-duration lockdown: parameter values, the bang-bang
lockdown and its admissibility, the derivative of `Φ_R` at an explicit state (with `R = 1`, where
it is `1/4`, and with `R = R₀ = 2`, where it vanishes), strict decrease of `Φ₂(·, 0)` on
`(0, 1/2]` and its failure beyond `1/2`, the unique final value in `[0, 1/2]` for explicit data,
an explicit solution under a complete lockdown (on which `ψ` vanishes for `α = 0` but not for
`α = 1/2`), non-vacuity witnesses for the final-value theorems built from a Kermack–McKendrick
solution, and the optimal value and optimal start: the optimal value is unique, `0` is not the
optimal value for `α = 1`, a negative time is never an optimal start, an optimal start reaches
the optimal value, and for `α = 1` the uncontrolled limit is the optimal value and every start
`T ≥ 0` is optimal. -/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.FixedDurationLockdownFinalSize

open Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize

/-! ### Parameters and controls -/

/-- For `β = 2` and `γ = 1`, `R₀ = 2` and `S_herd = 1/2 = 1 / R₀`. -/
example : basicReproductionNumber 2 1 = 2 ∧ herdImmunityThreshold 2 1 = 1 / 2 ∧
    herdImmunityThreshold 2 1 = (basicReproductionNumber 2 1)⁻¹ :=
  ⟨by norm_num [basicReproductionNumber], by norm_num [herdImmunityThreshold],
    herdImmunityThreshold_eq_inv 2 1⟩

/-- The lockdown `u_{1,3}` with `α = 1/2` is `1/2` inside `[1, 3]`, at both switching times, and
`1` outside. -/
example : lockdownControl (1 / 2) 1 3 2 = 1 / 2 ∧ lockdownControl (1 / 2) 1 3 1 = 1 / 2 ∧
    lockdownControl (1 / 2) 1 3 3 = 1 / 2 ∧ lockdownControl (1 / 2) 1 3 0 = 1 ∧
    lockdownControl (1 / 2) 1 3 4 = 1 := by
  norm_num [lockdownControl]

/-- The lockdown `u_{1,3}` is admissible in `U_{1/2,1,3}`. -/
example : lockdownControl (1 / 2) 1 3 ∈ controlSet (1 / 2) 1 3 :=
  lockdownControl_mem_controlSet (by norm_num)

/-- A control that also distances outside the window is not admissible. -/
example : (fun _ : ℝ => (1 / 2 : ℝ)) ∉ controlSet (1 / 2) 1 3 := by
  rintro ⟨-, -, h⟩
  have := h 0 (by norm_num)
  norm_num at this

/-- A control below the intensity bound on the window is not admissible. -/
example : (fun _ : ℝ => (1 / 4 : ℝ)) ∉ controlSet (1 / 2) 1 3 := by
  rintro ⟨-, h, -⟩
  have := (h 2 (by norm_num)).1
  norm_num at this

/-- With `α = 1` the lockdown is no lockdown. -/
theorem lockdownControl_one (T T' : ℝ) : lockdownControl 1 T T' = fun _ => 1 := by
  funext t
  simp [lockdownControl]

/-! ### The derivative of the invariant -/

/-- `S' = -u β S I` at the explicit state: `S(τ) = 1/2 - τ/4`, `I = 1/4`, `u = 1`, `β = 2`. -/
theorem hasDerivAt_example_S :
    HasDerivAt (fun τ : ℝ => 1 / 2 - τ / 4) (-(1 * 2 * (1 / 2 - 0 / 4) * (1 / 4))) 0 :=
  ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).div_const 4)).congr_deriv
    (by norm_num)

/-- `I' = u β S I - γ I = 0` at the explicit state, with `γ = 1`. -/
theorem hasDerivAt_example_I :
    HasDerivAt (fun _ : ℝ => (1 / 4 : ℝ)) (1 * 2 * (1 / 2 - 0 / 4) * (1 / 4) - 1 * (1 / 4)) 0 :=
  (hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).congr_deriv (by norm_num)

/-- At the state `S = 1/2`, `I = 1/4` with `u = 1`, `β = 2`, `γ = 1` (so `S' = -1/4`, `I' = 0`),
`d/dt Φ₁(S, I) = (β u / 1 - γ) I = 1/4`: the term `-log S` contributes `-S'/S = 1/2`. -/
example : HasDerivAt (fun τ : ℝ => finalSizeInvariant 1 (1 / 2 - τ / 4) (1 / 4)) (1 / 4) 0 :=
  (hasDerivAt_finalSizeInvariant (R := 1) (S := fun τ : ℝ => 1 / 2 - τ / 4)
    (I := fun _ : ℝ => (1 / 4 : ℝ)) hasDerivAt_example_S hasDerivAt_example_I
    (by norm_num)).congr_deriv (by norm_num)

/-- At the same state, `Φ_{R₀}` with `R₀ = β / γ = 2` is stationary. -/
example : HasDerivAt (fun τ : ℝ => finalSizeInvariant 2 (1 / 2 - τ / 4) (1 / 4)) 0 0 :=
  (hasDerivAt_finalSizeInvariant (R := 2) (S := fun τ : ℝ => 1 / 2 - τ / 4)
    (I := fun _ : ℝ => (1 / 4 : ℝ)) hasDerivAt_example_S hasDerivAt_example_I
    (by norm_num)).congr_deriv (by norm_num)

/-! ### The final value -/

/-- `log (1/4) = -2 log 2`. -/
theorem log_quarter : log (1 / 4 : ℝ) = -2 * log 2 := by
  rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

/-- `log (1/2) = -log 2`. -/
theorem log_half : log (1 / 2 : ℝ) = -log 2 := by
  rw [one_div, log_inv]

/-- `1/2 < log 2 < 1`, from `log x < x - 1` at `x = 1/2` and `x = 2`. -/
theorem log_two_bounds : 1 / 2 < log 2 ∧ log 2 < 1 := by
  have h1 := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  rw [log_half] at h1
  constructor <;> linarith

/-- `Φ₂(·, 0)` decreases on `(0, 1/2]`: `Φ₂(1/2, 0) < Φ₂(1/4, 0)`. -/
example : finalSizeInvariant 2 (1 / 2) 0 < finalSizeInvariant 2 (1 / 4) 0 :=
  finalSizeInvariant_zero_strictAntiOn (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- The same inequality from the values `Φ₂(1/4, 0) = 1/4 + log 2` and
`Φ₂(1/2, 0) = 1/2 + (log 2) / 2`. -/
example : finalSizeInvariant 2 (1 / 2) 0 < finalSizeInvariant 2 (1 / 4) 0 := by
  have := log_two_bounds.1
  simp only [finalSizeInvariant, log_quarter, log_half]
  norm_num at this ⊢
  linarith

/-- Beyond the threshold `1/2`, `Φ₂(·, 0)` increases again: `Φ₂(1/2, 0) < Φ₂(1, 0) = 1`. -/
example : finalSizeInvariant 2 (1 / 2) 0 < finalSizeInvariant 2 1 0 := by
  have := log_two_bounds.2
  simp only [finalSizeInvariant, log_half, log_one]
  norm_num at this ⊢
  linarith

/-- Larger final values correspond to smaller values of the invariant. -/
example : finalSizeInvariant 2 (1 / 2) 0 ≤ finalSizeInvariant 2 (1 / 4) 0 :=
  (finalSizeInvariant_zero_le_iff (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩).2 (by norm_num)

/-- For `R = 2`, the state `S = 1/2`, `I = (log 2) / 2 - 1/4 > 0` has
`Φ₂(S, I) = 1/4 + log 2 = Φ₂(1/4, 0)`, so its unique final value in `[0, 1/2]` is `1/4`. -/
example (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2⁻¹)
    (h : finalSizeInvariant 2 x 0 = finalSizeInvariant 2 (1 / 2) (log 2 / 2 - 1 / 4)) :
    x = 1 / 4 := by
  have hI : 0 ≤ log 2 / 2 - 1 / 4 := by
    have := log_two_bounds.1
    norm_num at this ⊢
    linarith
  obtain ⟨y, -, huniq⟩ := existsUnique_finalSizeInvariant_zero_eq (R := 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) hI
  have h14 : finalSizeInvariant 2 (1 / 4) 0 =
      finalSizeInvariant 2 (1 / 2) (log 2 / 2 - 1 / 4) := by
    simp only [finalSizeInvariant, log_quarter, log_half]
    ring
  rw [huniq x ⟨hx, h⟩, huniq (1 / 4) ⟨⟨by norm_num, by norm_num⟩, h14⟩]

/-- The value `Φ₂(1, 0) = 1`, reached at `x = 1` above the threshold, is reached in `[0, 1/2]`
at a point that is neither `0` (where Lean's `log 0 = 0` gives `Φ₂(0, 0) = 0`) nor the
threshold. -/
example : ∃ x ∈ Ioo (0 : ℝ) 2⁻¹, finalSizeInvariant 2 x 0 = 1 := by
  obtain ⟨x, ⟨hx, hfx⟩, -⟩ := existsUnique_finalSizeInvariant_zero_eq (R := 2) (S := 1) (I := 0)
    (by norm_num) one_pos le_rfl
  have h1 : finalSizeInvariant 2 1 0 = 1 := by simp [finalSizeInvariant]
  rw [h1] at hfx
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hfx⟩
  · rintro rfl
    simp [finalSizeInvariant] at hfx
  · rintro rfl
    have := log_two_bounds.2
    simp only [finalSizeInvariant, log_inv] at hfx
    norm_num at this hfx
    linarith

/-! ### An explicit solution under a complete lockdown -/

/-- Under the complete lockdown `u ≡ 0`, `S ≡ S₀` and `I(t) = I₀ e^{-γ t}` solve the controlled
SIR system. -/
theorem isSolution_complete_lockdown (β γ S₀ I₀ : ℝ) :
    IsSolution β γ (fun _ => 0) (fun _ => S₀) (fun t => I₀ * exp (-(γ * t))) where
  continuousOn_susceptible := continuousOn_const
  continuousOn_infected := by fun_prop
  intervalIntegrable_incidence t _ := by
    simp only [zero_mul]
    exact intervalIntegrable_const
  susceptible_eq t _ := by simp
  infected_eq t _ := by
    have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun t => I₀ * exp (-(γ * t)))
        (0 * β * S₀ * (I₀ * exp (-(γ * x))) - γ * (I₀ * exp (-(γ * x)))) x := fun x _ =>
      ((((hasDerivAt_id' x).const_mul γ).neg.exp).const_mul I₀).congr_deriv (by
        simp only [Pi.neg_apply]
        ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp

/-- For any solution with `u = 0` on `(1, 3)`, `S(3) = S(1)` and `I(3) = I(1) e^{-2 γ}`. -/
example (β γ : ℝ) (u S I : ℝ → ℝ) (h : IsSolution β γ u S I)
    (hu : ∀ s ∈ Ioo (1 : ℝ) 3, u s = 0) : S 3 = S 1 ∧ I 3 = I 1 * exp (-(2 * γ)) := by
  obtain ⟨h1, h2⟩ := h.eq_of_eqOn_zero zero_le_one (by norm_num) hu
  refine ⟨h1, ?_⟩
  rw [h2]
  ring_nf

/-- For `α = 0`, the switching function of the complete-lockdown solution vanishes. -/
example (β γ I₀ D : ℝ) (hI₀ : I₀ ≠ 0) (hD : 0 ≤ D) :
    switchingFunction γ 0 D (fun t => I₀ * exp (-(γ * t))) 0 = 0 :=
  (isSolution_complete_lockdown β γ 1 I₀).switchingFunction_eq_zero le_rfl hD (fun _ _ => rfl)
    (by simpa using hI₀)

/-- For `α = 1/2`, the same trajectory (with `γ = D = I₀ = 1`) gives `ψ(0) > 0`: `ψ` grows with
`α` at rate `γ ∫_T^{T+D} I(T + D) / I(t) dt > 0`. -/
example : 0 < switchingFunction 1 (1 / 2) 1 (fun t => 1 * exp (-(1 * t))) 0 := by
  have h0 := (isSolution_complete_lockdown 2 1 1 1).switchingFunction_eq_zero le_rfl zero_le_one
    (fun _ _ => rfl) (by simp)
  have hcont : Continuous fun t : ℝ => 1 * exp (-(1 * (0 + 1))) / (1 * exp (-(1 * t))) :=
    continuous_const.div (by fun_prop) fun t => by positivity
  have hpos : 0 < ∫ t in (0 : ℝ)..0 + 1, 1 * exp (-(1 * (0 + 1))) / (1 * exp (-(1 * t))) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
      (fun t _ => by positivity) (by norm_num)
  unfold switchingFunction at h0 ⊢
  linarith

/-! ### Non-vacuity of the final-value theorems -/

/-- A Kermack–McKendrick solution from `S(0) = 3/4`, `I(0) = 1/4` with `β = 2`, `γ = 1`. -/
theorem exists_uncontrolled :
    ∃ S I : ℝ → ℝ, IsSolution 2 1 (fun _ => 1) S I ∧ S 0 = 3 / 4 ∧ I 0 = 1 / 4 := by
  obtain ⟨S, I, R, hsir, hS0, hI0, -⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := 2) (γ := 1) (N := 1)
      zero_le_one (S₀ := 3 / 4) (I₀ := 1 / 4) (R₀ := 0) (by norm_num) (by norm_num) le_rfl
  exact ⟨S, I, isSolution_of_sir hsir, hS0, hI0⟩

/-- With `R₀ = 2`, the uncontrolled epidemic from `(3/4, 1/4)` ends below `S_herd = 1/2`, at the
root of `Φ₂(S_∞, 0) = Φ₂(3/4, 1/4)`. -/
example : ∃ S I : ℝ → ℝ, IsSolution 2 1 (fun _ => 1) S I ∧ S 0 = 3 / 4 ∧ I 0 = 1 / 4 ∧
    ∃ s, Tendsto S atTop (𝓝 s) ∧ Tendsto I atTop (𝓝 0) ∧ 0 < s ∧ s < 1 / 2 ∧
      finalSizeInvariant 2 s 0 = finalSizeInvariant 2 (3 / 4) (1 / 4) := by
  obtain ⟨S, I, h, hS0, hI0⟩ := exists_uncontrolled
  have hR : basicReproductionNumber 2 1 = 2 := by norm_num [basicReproductionNumber]
  obtain ⟨s, hs, hI, hs0, hlt, hΦ, -⟩ := h.tendsto_finalSusceptible one_pos (by rw [hR]; norm_num)
    le_rfl (fun _ _ => rfl) (by rw [hS0]; norm_num) (by rw [hI0]; norm_num)
  refine ⟨S, I, h, hS0, hI0, s, hs, hI, hs0, ?_, ?_⟩
  · simpa [herdImmunityThreshold] using hlt
  · rwa [hR, hS0, hI0] at hΦ

/-- The bang-bang theorems apply to the same solution, viewed as a lockdown with `α = 1` on
`[0, 1]`: it has a final value below `S_herd`, and the end-of-lockdown formula reduces to the
conservation of `Φ₂`. -/
example : ∃ S I : ℝ → ℝ, IsSolution 2 1 (lockdownControl 1 0 1) S I ∧
    (∃ s, IsFinalSusceptible 2 1 (3 / 4) (1 / 4) (lockdownControl 1 0 1) s ∧ s < 1 / 2) ∧
    finalSizeInvariant 2 (S 1) (I 1) = finalSizeInvariant 2 (3 / 4) (1 / 4) := by
  obtain ⟨S, I, h, hS0, hI0⟩ := exists_uncontrolled
  rw [← lockdownControl_one 0 1] at h
  have hR : basicReproductionNumber 2 1 = 2 := by norm_num [basicReproductionNumber]
  obtain ⟨s, hs, -, hlt, -⟩ := h.isFinalSusceptible_lockdownControl one_pos (by rw [hR]; norm_num)
    le_rfl zero_le_one (by rw [hS0]; norm_num) (by rw [hI0]; norm_num)
  have hend := h.finalSizeInvariant_lockdownControl two_ne_zero one_pos le_rfl zero_le_one
    (by rw [hS0]; norm_num)
  refine ⟨S, I, h, ⟨s, hS0 ▸ hI0 ▸ hs, by simpa [herdImmunityThreshold] using hlt⟩, ?_⟩
  rw [hR, hS0, hI0] at hend
  rw [hend]
  simp

/-! ### The optimal value and the optimal start -/

/-- The optimal value is unique: two values satisfying `IsOptimalFinalSusceptible` for the same
data are each reached by an admissible control, so each bounds the other. -/
theorem isOptimalFinalSusceptible_unique {β γ α D S₀ I₀ v w : ℝ}
    (hv : IsOptimalFinalSusceptible β γ α D S₀ I₀ v)
    (hw : IsOptimalFinalSusceptible β γ α D S₀ I₀ w) : v = w := by
  obtain ⟨⟨T, u, hT, hu, hvu⟩, hvmax⟩ := hv
  obtain ⟨⟨T', u', hT', hu', hwu⟩, hwmax⟩ := hw
  exact le_antisymm (hwmax T u v hT hu hvu) (hvmax T' u' w hT' hu' hwu)

/-- With `α = 1` the bang-bang lockdown `u_{0,D}` is admissible and equals `u ≡ 1`, so the
positive limit `S_∞` of the uncontrolled epidemic from `(3/4, 1/4)` with `β = 2`, `γ = 1` bounds
the optimal value from below: `0` is not the optimal value. -/
example (D : ℝ) : ¬ IsOptimalFinalSusceptible 2 1 1 D (3 / 4) (1 / 4) 0 := by
  rintro ⟨-, hmax⟩
  obtain ⟨S, I, h, hS0, hI0⟩ := exists_uncontrolled
  have hR : 1 < basicReproductionNumber 2 1 := by norm_num [basicReproductionNumber]
  obtain ⟨s, hs, -, hs0, -⟩ := h.tendsto_finalSusceptible one_pos hR le_rfl (fun _ _ => rfl)
    (by rw [hS0]; norm_num) (by rw [hI0]; norm_num)
  rw [← lockdownControl_one 0 (0 + D)] at h
  have := hmax 0 (lockdownControl 1 0 (0 + D)) s le_rfl (lockdownControl_mem_controlSet le_rfl)
    ⟨S, I, h, hS0, hI0, hs⟩
  linarith

/-- A negative time is never an optimal start. -/
example (β γ α D S₀ I₀ T : ℝ) (hT : T < 0) : ¬ IsOptimalLockdownStart β γ α D S₀ I₀ T := by
  rintro ⟨hT0, -⟩
  linarith

/-- An optimal start `T*` reaches the optimal value: every `v` satisfying
`IsOptimalFinalSusceptible` is a limit of the susceptible fraction under `u_{T*,T*+D}`. -/
example {β γ α D S₀ I₀ Tstar v : ℝ} (h : IsOptimalLockdownStart β γ α D S₀ I₀ Tstar)
    (hv : IsOptimalFinalSusceptible β γ α D S₀ I₀ v) :
    IsFinalSusceptible β γ S₀ I₀ (lockdownControl α Tstar (Tstar + D)) v := by
  obtain ⟨-, w, hw, hfin⟩ := h
  rwa [isOptimalFinalSusceptible_unique hv hw]

/-- With `α = 1` the only admissible control is `u ≡ 1`. -/
theorem eq_one_of_mem_controlSet_one {T T' : ℝ} {u : ℝ → ℝ} (hu : u ∈ controlSet 1 T T') :
    u = fun _ => 1 := by
  obtain ⟨-, hin, hout⟩ := hu
  funext t
  by_cases ht : t ∈ Icc T T'
  · exact le_antisymm (hin t ht).2 (hin t ht).1
  · exact hout t ht

/-- All limits of uncontrolled solutions from `(3/4, 1/4)` with `β = 2`, `γ = 1` are equal: each
is the root in `[0, 1/2]` of `Φ₂(x, 0) = Φ₂(3/4, 1/4)`. -/
theorem isFinalSusceptible_uncontrolled_unique {s s' : ℝ}
    (hs : IsFinalSusceptible 2 1 (3 / 4) (1 / 4) (fun _ => 1) s)
    (hs' : IsFinalSusceptible 2 1 (3 / 4) (1 / 4) (fun _ => 1) s') : s = s' := by
  obtain ⟨S, I, h, hS0, hI0, hlim⟩ := hs
  obtain ⟨S', I', h', hS0', hI0', hlim'⟩ := hs'
  have hR : 1 < basicReproductionNumber 2 1 := by norm_num [basicReproductionNumber]
  obtain ⟨x, hx, -, -, -, -, huniq⟩ := h.tendsto_finalSusceptible one_pos hR le_rfl
    (fun _ _ => rfl) (by rw [hS0]; norm_num) (by rw [hI0]; norm_num)
  obtain ⟨x', hx', -, hx0, hxlt, hΦ, -⟩ := h'.tendsto_finalSusceptible one_pos hR le_rfl
    (fun _ _ => rfl) (by rw [hS0']; norm_num) (by rw [hI0']; norm_num)
  rw [tendsto_nhds_unique hlim hx, tendsto_nhds_unique hlim' hx']
  exact (huniq x' ⟨hx0.le, hxlt.le⟩ (by rw [hΦ, hS0, hI0, hS0', hI0'])).symm

/-- With `α = 1` and `β = 2`, `γ = 1`, the positive limit of the uncontrolled epidemic from
`(3/4, 1/4)` is the optimal value for every duration `D`, and every start `T ≥ 0` is an optimal
start, so both definitions are satisfiable. -/
example (D : ℝ) : ∃ v, 0 < v ∧ IsOptimalFinalSusceptible 2 1 1 D (3 / 4) (1 / 4) v ∧
    ∀ T, 0 ≤ T → IsOptimalLockdownStart 2 1 1 D (3 / 4) (1 / 4) T := by
  obtain ⟨S, I, h, hS0, hI0⟩ := exists_uncontrolled
  have hR : 1 < basicReproductionNumber 2 1 := by norm_num [basicReproductionNumber]
  obtain ⟨s, hs, -, hs0, -⟩ := h.tendsto_finalSusceptible one_pos hR le_rfl (fun _ _ => rfl)
    (by rw [hS0]; norm_num) (by rw [hI0]; norm_num)
  have hfin : IsFinalSusceptible 2 1 (3 / 4) (1 / 4) (fun _ => 1) s := ⟨S, I, h, hS0, hI0, hs⟩
  have hopt : IsOptimalFinalSusceptible 2 1 1 D (3 / 4) (1 / 4) s := by
    refine ⟨⟨0, fun _ => 1, le_rfl, ?_, hfin⟩, fun T u s' _ hu hs' => ?_⟩
    · rw [← lockdownControl_one 0 (0 + D)]
      exact lockdownControl_mem_controlSet le_rfl
    · obtain rfl := eq_one_of_mem_controlSet_one (T := T) (T' := T + D) (u := u) hu
      exact (isFinalSusceptible_uncontrolled_unique (s := s') hs' hfin).le
  refine ⟨s, hs0, hopt, fun T hT => ⟨hT, s, hopt, ?_⟩⟩
  rw [lockdownControl_one]
  exact hfin

end DomainsTest.Biology.Epidemiology.FixedDurationLockdownFinalSize
