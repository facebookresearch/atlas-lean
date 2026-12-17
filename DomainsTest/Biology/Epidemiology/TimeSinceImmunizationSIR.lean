/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tests for the time-since-immunization SIR model with several vaccines.

* Values of `Φ` at `1/2`, `2` and `-1`, and of `ρ_R` with `ρ_R⁻ = 2`, `ρ_S = 7`, `T_R = 4` at
  `τ = 2` and `τ = 8`.
* `mkv_of_deriv`: a density whose derivative along every characteristic is the balance term
  solves the McKendrick–von Foerster equation along characteristics.
* Four exact solutions:
  `X₁` for a model `M₁` with two vaccines (`ρ_S = 7`, `θ = 6`, `μ = 5`, `T_R = 4`, `ρ_R(τ) = τ`,
  windows `2` and `3`, `ρ₁(τ) = 2 τ`, `ρ₂(τ) = τ + 3`) and dosing rates `t²`, `t³`, with no
  infection on `[0, 3/2]`, a recovered density from the initial profile and kinks of `S` and `I`
  at `0` and `3/2`, so that only derivatives within `[0, 3/2]` exist there;
  `X₃` with constant `I = 2`, no reinfection, `μ = 5` and transported doses;
  `X₂`, stationary with `I = 4`, no mortality, and residual susceptibilities
  `1 / (4 (1 + τ))` and `1 / (2 (1 + τ))` that depend on `τ`;
  `X₅` with `I(t) = 2 + 3 t`, `ρ_R = 1/3`, `μ = 5`, a recovered density
  `3 (2 + 3 (t - τ)) exp(-(2 τ + 3 t τ - 3 τ² / 2) / 3)`, and a vaccinated cohort from the
  initial profile that supplies the return flux.
* `𝓡₀`, the susceptibility-weighted population and the total population of a trajectory `Y` of
  `M₁` at time `1`: `1567 / 132`, `1567 / 12` and `38`.
* Non-solutions that fail one clause of `Model.IsSolution`: the susceptible equation (an extra
  unit rate), the infected equation (`I(t) = t` in a model without infection), the recovered and
  the vaccinated boundary conditions (one extra individual at every age), the susceptible
  equation at time `0` only (an extra dose at that time) and at time `3/2` only (a jump of `S`
  there), and the infected equation at time `0` only and at time `3/2` only (a jump of `I` there,
  in a model with `ρ_S = θ = 0` and no reinfection).
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.TimeSinceImmunizationSIR

open Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
open Domains.Biology.Epidemiology

/-! ### The profiles -/

example : risingProfile (1 / 2) = 5 / 16 := by norm_num [risingProfile]

example : risingProfile 2 = -16 := by norm_num [risingProfile]

example : risingProfile (-1) = -7 := by norm_num [risingProfile]

example : recoverySusceptibility 2 7 4 2 = 57 / 16 := by
  norm_num [recoverySusceptibility, risingProfile]

example : recoverySusceptibility 2 7 4 8 = -78 := by
  norm_num [recoverySusceptibility, risingProfile]

/-! ### A transport helper -/

/-- A density whose derivative along every characteristic `τ - t = c` inside the time window
`[0, Tend]` and the ages `τ ≥ 0` is `f`, with `f` continuous there, solves the
McKendrick–von Foerster equation along characteristics. -/
theorem mkv_of_deriv {Tend : ℝ} {f : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hb : ∀ t, 0 < t → t ≤ Tend → u t 0 = b t)
    (hd : ∀ c s, 0 ≤ s → s ≤ Tend → 0 ≤ c + s →
      HasDerivAt (fun r => u r (c + r)) (f s (c + s)) s)
    (hf : ∀ c, ContinuousOn (fun s => f s (c + s)) {s | 0 ≤ s ∧ s ≤ Tend ∧ 0 ≤ c + s}) :
    McKendrickVonFoerster.IsSolution Tend f (u 0) b u := by
  have hseg : ∀ t a h, 0 ≤ t → t ≤ Tend → 0 ≤ a → 0 ≤ h → h ≤ min t a →
      Icc (t - h) t ⊆ {s | 0 ≤ s ∧ s ≤ Tend ∧ 0 ≤ (a - t) + s} := by
    intro t a h ht hT ha hh hha s hs
    have h1 := min_le_left t a
    have h2 := min_le_right t a
    exact ⟨by linarith [hs.1], by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun _ _ => rfl, hb, ?_, ?_⟩
  · intro t a ht hT ha
    have := (hf (a - t)).mono (hseg t a (min t a) ht hT ha (le_min ht ha) le_rfl)
    rw [← uIcc_of_le (by linarith [min_le_left t a, le_min ht ha] : t - min t a ≤ t)] at this
    exact this.intervalIntegrable
  · intro t a h ht hT ha hh hha
    have hle : t - h ≤ t := by linarith
    have hsub := hseg t a h ht hT ha hh hha
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => u r ((a - t) + r)) (f' := fun s => f s ((a - t) + s))
      (fun x hx => by
        rw [uIcc_of_le hle] at hx
        exact hd (a - t) x (hsub hx).1 (hsub hx).2.1 (hsub hx).2.2)
      (by
        have := (hf (a - t)).mono hsub
        rw [← uIcc_of_le hle] at this
        exact this.intervalIntegrable)
    simp only [McKendrickVonFoerster.charIntegral]
    simp only [sub_add_cancel] at hftc
    have e1 : a - t + (t - h) = a - h := by ring
    rw [e1] at hftc
    linarith

/-! ### A solution with no infection and time-dependent dosing -/

/-- A kink that vanishes on `[0, 3/2]`: `max (-t) 0 + max (t - 3/2) 0`. -/
noncomputable def kink (t : ℝ) : ℝ := max (-t) 0 + max (t - 3 / 2) 0

theorem kink_eq_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 2)) : kink t = 0 := by
  simp only [kink]
  rw [max_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  norm_num

theorem hasDerivWithinAt_kink {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 2)) :
    HasDerivWithinAt kink 0 (Icc 0 (3 / 2)) t :=
  (hasDerivWithinAt_const t _ 0).congr (fun _ hx => kink_eq_zero hx) (kink_eq_zero ht)

/-- Infectivity `7`, recovery rate `6`, mortality `5`, recovery window `4`, residual
susceptibility `ρ_R(τ) = τ` after recovery, and two vaccines with windows `2` and `3` and
residual susceptibilities `2 τ` and `τ + 3`. -/
noncomputable def M₁ : Model 2 where
  ρS := 7
  θ := 6
  μ := 5
  TR := 4
  ρR := fun τ => τ
  T := ![2, 3]
  ρV := ![fun τ => 2 * τ, fun τ => τ + 3]

/-- The dosing rates `t²` and `t³`. -/
noncomputable def p₁ : Fin 2 → ℝ → ℝ := ![fun t => t ^ 2, fun t => t ^ 3]

/-- The susceptible polynomial `6 - 7 t + 15/2 t² - 8/3 t³`. -/
noncomputable def S₁ (t : ℝ) : ℝ := 6 - 7 * t + 15 / 2 * t ^ 2 - 8 / 3 * t ^ 3

theorem hasDerivAt_S₁ (t : ℝ) : HasDerivAt S₁ (-7 + 15 * t - 8 * t ^ 2) t := by
  have h := ((((hasDerivAt_id t).const_mul 7).const_sub 6).fun_add
    (((hasDerivAt_pow 2 t).const_mul (15 / 2)))).fun_sub ((hasDerivAt_pow 3 t).const_mul (8 / 3))
  convert h using 1
  · ext x; simp [S₁]
  · simp; ring

/-- No infection on `[0, 3/2]`; the recovered density `(max (τ - t) 0)²` comes from the initial
profile; the vaccinated densities `(t - τ)²` and `(t - τ)³` come from the doses. Kinks outside
`[0, 3/2]`. -/
noncomputable def X₁ : Trajectory 2 where
  S := fun t => S₁ t + kink t
  I := kink
  R := fun t τ => max (τ - t) 0 ^ 2
  V := ![fun t τ => (t - τ) ^ 2, fun t τ => (t - τ) ^ 3]

theorem transport_V₁_zero : McKendrickVonFoerster.IsSolution (3 / 2)
    (fun t τ => -(M₁.ρV 0 τ * X₁.V 0 t τ * X₁.I t)) (X₁.V 0 0) (p₁ 0) (X₁.V 0) := by
    · refine mkv_of_deriv (fun t _ _ => ?_) (fun c s hs hsT _ => ?_) (fun c => ?_)
      · simp [X₁, p₁]
      · have : (fun r => X₁.V 0 r (c + r)) = fun _ => c ^ 2 := by
          ext r; simp [X₁]
        rw [this]
        convert hasDerivAt_const s (c ^ 2) using 1
        simp [X₁, kink_eq_zero ⟨hs, hsT⟩]
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun s hs => ?_
        simp [X₁, kink_eq_zero ⟨hs.1, hs.2.1⟩]

theorem transport_V₁_one : McKendrickVonFoerster.IsSolution (3 / 2)
    (fun t τ => -(M₁.ρV 1 τ * X₁.V 1 t τ * X₁.I t)) (X₁.V 1 0) (p₁ 1) (X₁.V 1) := by
    · refine mkv_of_deriv (fun t _ _ => ?_) (fun c s hs hsT _ => ?_) (fun c => ?_)
      · simp [X₁, p₁]
      · have : (fun r => X₁.V 1 r (c + r)) = fun _ => (-c) ^ 3 := by
          ext r; simp [X₁]
        rw [this]
        convert hasDerivAt_const s ((-c) ^ 3) using 1
        simp [X₁, kink_eq_zero ⟨hs, hsT⟩]
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun s hs => ?_
        simp [X₁, kink_eq_zero ⟨hs.1, hs.2.1⟩]

theorem isSolution_X₁ : M₁.IsSolution p₁ (3 / 2) X₁ := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, fun j => ?_⟩
  · have h : HasDerivWithinAt X₁.S (-7 + 15 * t - 8 * t ^ 2) (Icc 0 (3 / 2)) t :=
      ((hasDerivAt_S₁ t).hasDerivWithinAt).congr (fun x hx => by simp [X₁, kink_eq_zero hx])
        (by simp [X₁, kink_eq_zero ht])
    convert h using 1
    simp only [M₁, X₁, p₁, Fin.sum_univ_two, kink_eq_zero ht, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [max_eq_left (by linarith [ht.2])]
    ring
  · refine (hasDerivWithinAt_kink ht).congr_deriv ?_
    rw [show X₁.I t = 0 from kink_eq_zero ht]
    ring
  · refine mkv_of_deriv (fun t ht htT => ?_) (fun c s hs hsT hcs => ?_) (fun c => ?_)
    · simp [X₁, M₁, kink_eq_zero ⟨ht.le, htT⟩, ht.le]
    · have : (fun r => X₁.R r (c + r)) = fun _ => max c 0 ^ 2 := by
        ext r; simp [X₁]
      rw [this]
      convert hasDerivAt_const s (max c 0 ^ 2) using 1
      simp [X₁, kink_eq_zero ⟨hs, hsT⟩]
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun s hs => ?_
      simp [X₁, kink_eq_zero ⟨hs.1, hs.2.1⟩]
  · fin_cases j
    · exact transport_V₁_zero
    · exact transport_V₁_one

/-! ### Calculus helpers -/

theorem integral_of_deriv {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (f x) x) (hf : ContinuousOn f (Icc a b)) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hF x (by rwa [uIcc_of_le hab] at hx))
    (hf.intervalIntegrable_of_Icc hab)

theorem hasDerivAt_div_one {c d x : ℝ} (hx : d + x ≠ 0) :
    HasDerivAt (fun y => c / (d + y)) (-c / (d + x) ^ 2) x := by
  have h := (hasDerivAt_const x c).fun_div ((hasDerivAt_id' x).const_add d) hx
  convert h using 1
  ring

theorem hasDerivAt_div_two {c d x : ℝ} (hx : d + x ≠ 0) :
    HasDerivAt (fun y => c / (d + y) ^ 2) (-(2 * c) / (d + x) ^ 3) x := by
  have h := (hasDerivAt_const x c).fun_div (((hasDerivAt_id' x).const_add d).fun_pow 2)
    (pow_ne_zero 2 hx)
  convert h using 1
  field_simp
  ring

/-! ### A solution with constant infection and pure transport -/

/-- Infectivity `1/2`, recovery rate `3`, mortality `5`, recovery window `7`, two vaccines with
windows `4` and `6`, and no reinfection. -/
noncomputable def M₃ : Model 2 where
  ρS := 1 / 2
  θ := 3
  μ := 5
  TR := 7
  ρR := fun _ => 0
  T := ![4, 6]
  ρV := ![fun _ => 0, fun _ => 0]

/-- The dosing rates `-t²/2 - t/2` and `2 t`. -/
noncomputable def p₃ : Fin 2 → ℝ → ℝ := ![fun t => -(t ^ 2 / 2) - t / 2, fun t => 2 * t]

/-- `S = 16`, `I = 2`, `R(t, τ) = 6 + 4 max (τ - t) 0`, and the doses transported. -/
noncomputable def X₃ : Trajectory 2 where
  S := fun _ => 16
  I := fun _ => 2
  R := fun t τ => 6 + 4 * max (τ - t) 0
  V := ![fun t τ => -((t - τ) ^ 2 / 2) - (t - τ) / 2, fun t τ => 2 * (t - τ)]

theorem isSolution_X₃ : M₃.IsSolution p₃ (3 / 2) X₃ := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, fun j => ?_⟩
  · refine (hasDerivWithinAt_const t _ (16 : ℝ)).congr_deriv ?_
    simp only [M₃, X₃, p₃, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [max_eq_left (by linarith [ht.2])]
    ring
  · refine (hasDerivWithinAt_const t _ (2 : ℝ)).congr_deriv ?_
    simp [Model.weightedSusceptibles, M₃, X₃]
    norm_num
  · refine mkv_of_deriv (fun t ht _ => ?_) (fun c s _ _ _ => ?_)
      (fun c => (continuousOn_const (c := (0 : ℝ))).congr fun s _ => by simp [M₃])
    · simp [X₃, M₃, ht.le]; norm_num
    · have : (fun r => X₃.R r (c + r)) = fun _ => 6 + 4 * max c 0 := by ext r; simp [X₃]
      rw [this]; convert hasDerivAt_const s (6 + 4 * max c 0) using 1; simp [M₃]
  · fin_cases j
    · refine mkv_of_deriv (fun t _ _ => by simp [X₃, p₃]) (fun c s _ _ _ => ?_)
        (fun c => (continuousOn_const (c := (0 : ℝ))).congr fun s _ => by simp [M₃])
      change HasDerivAt (fun r => X₃.V 0 r (c + r))
        (-(M₃.ρV 0 (c + s) * X₃.V 0 s (c + s) * X₃.I s)) s
      have : (fun r => X₃.V 0 r (c + r)) = fun _ => -((-c) ^ 2 / 2) - (-c) / 2 := by
        ext r; simp [X₃]
      rw [this]; convert hasDerivAt_const s (-((-c) ^ 2 / 2) - (-c) / 2) using 1; simp [M₃]
    · refine mkv_of_deriv (fun t _ _ => by simp [X₃, p₃]) (fun c s _ _ _ => ?_)
        (fun c => (continuousOn_const (c := (0 : ℝ))).congr fun s _ => by simp [M₃])
      change HasDerivAt (fun r => X₃.V 1 r (c + r))
        (-(M₃.ρV 1 (c + s) * X₃.V 1 s (c + s) * X₃.I s)) s
      have : (fun r => X₃.V 1 r (c + r)) = fun _ => 2 * (-c) := by
        ext r; simp [X₃]
      rw [this]; convert hasDerivAt_const s (2 * (-c)) using 1; simp [M₃]

/-! ### A stationary solution with age-dependent reinfection -/

/-- Infectivity `1/14`, recovery rate `3`, no mortality, recovery window `2`, residual
susceptibility `1 / (4 (1 + τ))` after recovery, and one vaccine with window `1/2` and residual
susceptibility `1 / (2 (1 + τ))`. -/
noncomputable def M₂ : Model 1 where
  ρS := 1 / 14
  θ := 3
  μ := 0
  TR := 2
  ρR := fun τ => 1 / (4 * (1 + τ))
  T := ![1 / 2]
  ρV := ![fun τ => 1 / (2 * (1 + τ))]

/-- The constant dosing rate `18/5`. -/
noncomputable def p₂ : Fin 1 → ℝ → ℝ := ![fun _ => 18 / 5]

/-- `S = 7`, `I = 4`, `R(t, τ) = 12 / (1 + τ)`, `V(t, τ) = (18/5) / (1 + τ)²`. -/
noncomputable def X₂ : Trajectory 1 where
  S := fun _ => 7
  I := fun _ => 4
  R := fun _ τ => 12 / (1 + τ)
  V := ![fun _ τ => 18 / 5 / (1 + τ) ^ 2]

theorem integral_R₂ : ∫ τ in (0 : ℝ)..2, 1 / (4 * (1 + τ)) * (12 / (1 + τ)) = 2 := by
  rw [integral_of_deriv (F := fun τ => -3 / (1 + τ)) (by norm_num)]
  · norm_num
  · intro x hx
    have hx' : 1 + x ≠ 0 := by linarith [hx.1]
    convert hasDerivAt_div_one (c := -3) hx' using 1
    field_simp
    ring
  · refine ContinuousOn.mul ?_ ?_ <;>
      refine continuousOn_const.div (by fun_prop) fun x hx => ?_ <;> nlinarith [hx.1]

theorem integral_V₂ :
    ∫ τ in (0 : ℝ)..1 / 2, 1 / (2 * (1 + τ)) * (18 / 5 / (1 + τ) ^ 2) = 1 / 2 := by
  rw [integral_of_deriv (F := fun τ => -(9 / 10) / (1 + τ) ^ 2) (by norm_num)]
  · norm_num
  · intro x hx
    have hx' : 1 + x ≠ 0 := by linarith [hx.1]
    convert hasDerivAt_div_two (c := -(9 / 10)) hx' using 1
    field_simp
    ring
  · refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_const.div (by fun_prop) fun x hx => by nlinarith [hx.1]
    · exact continuousOn_const.div (by fun_prop) fun x hx => by
        have : 0 < 1 + x := by linarith [hx.1]
        positivity

theorem transport_V₂ : McKendrickVonFoerster.IsSolution 6
    (fun t τ => -(M₂.ρV 0 τ * X₂.V 0 t τ * X₂.I t)) (X₂.V 0 0) (p₂ 0) (X₂.V 0) := by
  refine mkv_of_deriv (fun t _ _ => by simp [X₂, p₂]) (fun c s _ _ hcs => ?_) (fun c => ?_)
  · have hx : 1 + c + s ≠ 0 := by linarith
    have h := hasDerivAt_div_two (c := 18 / 5) (d := 1 + c) (x := s) hx
    convert h using 1
    · ext r; simp only [X₂, Matrix.cons_val_zero]; ring_nf
    · simp only [M₂, X₂, Matrix.cons_val_zero]
      rw [show 1 + (c + s) = 1 + c + s by ring]
      field_simp
      ring
  · refine ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const)
    · exact continuousOn_const.div (by fun_prop) fun s hs => by nlinarith [hs.2.2]
    · exact continuousOn_const.div (by fun_prop) fun s hs => by
        have : 0 < 1 + (c + s) := by linarith [hs.2.2]
        positivity

theorem isSolution_X₂ : M₂.IsSolution p₂ 6 X₂ := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, fun j => ?_⟩
  · refine (hasDerivWithinAt_const t _ (7 : ℝ)).congr_deriv ?_
    simp [M₂, X₂, p₂]
    norm_num
  · refine (hasDerivWithinAt_const t _ (4 : ℝ)).congr_deriv ?_
    simp only [Model.weightedSusceptibles, M₂, X₂, Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [integral_R₂, integral_V₂]
    norm_num
  · refine mkv_of_deriv (fun t _ _ => by simp [X₂, M₂]; norm_num) (fun c s _ _ hcs => ?_)
      (fun c => ?_)
    · have hx : 1 + c + s ≠ 0 := by linarith
      have h := hasDerivAt_div_one (c := 12) (d := 1 + c) (x := s) hx
      convert h using 1
      · ext r; simp only [X₂]; ring_nf
      · simp only [M₂, X₂]
        rw [show 1 + (c + s) = 1 + c + s by ring]
        field_simp
    · refine ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const)
      · exact continuousOn_const.div (by fun_prop) fun s hs => by nlinarith [hs.2.2]
      · exact continuousOn_const.div (by fun_prop) fun s hs => by nlinarith [hs.2.2]
  · fin_cases j
    exact transport_V₂

/-! ### A solution with growing infection and a returning vaccinated cohort -/

/-- Infectivity `1/2`, recovery rate `3`, mortality `5`, recovery window `7`, residual
susceptibility `1/3` after recovery, and one vaccine with window `4` and full protection. -/
noncomputable def M₅ : Model 1 where
  ρS := 1 / 2
  θ := 3
  μ := 5
  TR := 7
  ρR := fun _ => 1 / 3
  T := ![4]
  ρV := ![fun _ => 0]

/-- The factor `exp (-(14 + 21 t - 147/2) / 3)` of recovered individuals reaching the end of
their window. -/
noncomputable def e₅ (t : ℝ) : ℝ := exp (-(1 / 3 * (2 * 7 + 3 * t * 7 - 3 * 7 ^ 2 / 2)))

/-- The return flux the vaccinated cohort must supply. -/
noncomputable def h₅ (t : ℝ) : ℝ := -18 / (2 + 3 * t) ^ 2 + 21 * e₅ t + 13 + 15 * t

/-- The vaccinated cohort profile: `h₅ (y + 4)` for `y < 0` and `0` for `y ≥ 0`. -/
noncomputable def G₅ (y : ℝ) : ℝ := if y < 0 then h₅ (y + 4) else 0

/-- `I = 2 + 3 t`, `R(t, τ) = 3 (2 + 3 (t - τ)) exp (-(2 τ + 3 t τ - 3 τ² / 2) / 3)`,
`V(t, τ) = G₅ (t - τ)`, and `S = 2 (3 / I + 5 + 3 e₅)`. -/
noncomputable def X₅ : Trajectory 1 where
  S := fun t => 2 * (3 / (2 + 3 * t) + 5 + 3 * e₅ t)
  I := fun t => 2 + 3 * t
  R := fun t τ => 3 * (2 + 3 * (t - τ)) * exp (-(1 / 3 * (2 * τ + 3 * t * τ - 3 * τ ^ 2 / 2)))
  V := ![fun t τ => G₅ (t - τ)]

/-- The vaccinated cohort doses nothing at positive times. -/
noncomputable def p₅ : Fin 1 → ℝ → ℝ := ![G₅]

theorem hasDerivAt_e₅ (t : ℝ) : HasDerivAt e₅ (-7 * e₅ t) t := by
  have h : HasDerivAt (fun t => -(1 / 3 * (2 * 7 + 3 * t * 7 - 3 * 7 ^ 2 / 2))) (-7) t := by
    have := ((((hasDerivAt_id' t).const_mul 3).mul_const 7).const_add (2 * 7)).sub_const
      (3 * 7 ^ 2 / 2) |>.const_mul (1 / 3) |>.fun_neg
    convert this using 1
    ring
  refine h.exp.congr_deriv ?_
  unfold e₅
  ring

theorem integral_R₅ (t : ℝ) : ∫ τ in (0 : ℝ)..7, 1 / 3 * X₅.R t τ = 3 * (1 - e₅ t) := by
  rw [integral_of_deriv (F := fun τ => -3 * exp (-(1 / 3 * (2 * τ + 3 * t * τ - 3 * τ ^ 2 / 2))))
    (by norm_num)]
  · simp [e₅]; ring
  · intro x _
    have hq : HasDerivAt (fun τ => -(1 / 3 * (2 * τ + 3 * t * τ - 3 * τ ^ 2 / 2)))
        (-(1 / 3 * (2 + 3 * t - 3 * x))) x := by
      have := ((((hasDerivAt_id' x).const_mul 2).fun_add ((hasDerivAt_id' x).const_mul (3 * t))
        ).fun_sub (((hasDerivAt_pow 2 x).const_mul 3).div_const 2)).const_mul (1 / 3) |>.fun_neg
      convert this using 1
      norm_num
      ring
    convert hq.exp.const_mul (-3) using 1
    simp only [X₅]
    ring
  · exact Continuous.continuousOn (by simp only [X₅]; fun_prop)

theorem isSolution_X₅ : M₅.IsSolution p₅ (3 / 2) X₅ := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, fun j => ?_⟩
  · have hI : 2 + 3 * t ≠ 0 := by linarith [ht.1]
    have hd : HasDerivAt X₅.S (2 * (-(3 * 3) / (2 + 3 * t) ^ 2 + 3 * (-7 * e₅ t))) t := by
      have h1 := (hasDerivAt_const t (3 : ℝ)).fun_div
        (((hasDerivAt_id' t).const_mul 3).const_add 2) hI
      have := (((h1.add_const 5).fun_add ((hasDerivAt_e₅ t).const_mul 3))).const_mul 2
      refine this.congr_deriv ?_
      ring
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have hG1 : G₅ (t - 4) = h₅ t := by
      simp only [G₅, show t - 4 < 0 by linarith [ht.2], ↓reduceIte, sub_add_cancel]
    have hG2 : G₅ t = 0 := by simp [G₅, not_lt.2 ht.1]
    simp only [M₅, X₅, p₅, Fin.sum_univ_one, Matrix.cons_val_zero, hG1, hG2, h₅]
    have he : exp (-(1 / 3 * (2 * 7 + 3 * t * 7 - 3 * 7 ^ 2 / 2))) = e₅ t := rfl
    rw [he]
    field_simp
    ring
  · have hI : 2 + 3 * t ≠ 0 := by linarith [ht.1]
    have hd : HasDerivAt X₅.I 3 t := by
      refine (((hasDerivAt_id' t).const_mul 3).const_add 2).congr_deriv ?_
      ring
    refine hd.hasDerivWithinAt.congr_deriv ?_
    simp only [Model.weightedSusceptibles, Fin.sum_univ_one]
    have h0 : ∫ τ in (0 : ℝ)..M₅.T 0, M₅.ρV 0 τ * X₅.V 0 t τ = 0 := by simp [M₅]
    rw [h0, show (∫ τ in (0 : ℝ)..M₅.TR, M₅.ρR τ * X₅.R t τ) = 3 * (1 - e₅ t) from integral_R₅ t]
    simp only [M₅, X₅]
    field_simp
    ring
  · refine mkv_of_deriv (fun t _ _ => ?_) (fun c s _ _ _ => ?_) (fun c => ?_)
    · simp [X₅, M₅]
    · have hq : HasDerivAt (fun r => -(1 / 3 * (2 * (c + r) + 3 * r * (c + r) -
          3 * (c + r) ^ 2 / 2))) (-(1 / 3 * (2 + 3 * s))) s := by
        have := ((((hasDerivAt_id' s).const_mul 2).fun_add (((hasDerivAt_pow 2 s).const_mul
          (3 / 2)))).const_add (2 * c - 3 / 2 * c ^ 2)).const_mul (1 / 3) |>.fun_neg
        convert this using 1
        · ext r; ring
        · simp; ring
      convert hq.exp.const_mul (3 * (2 - 3 * c)) using 1
      · ext r; simp only [X₅]; ring_nf
      · simp only [M₅, X₅]; ring_nf
    · exact Continuous.continuousOn (by simp only [M₅, X₅]; fun_prop)
  · fin_cases j
    refine mkv_of_deriv (fun t _ _ => by simp [X₅, p₅]) (fun c s _ _ _ => ?_)
      (fun c => (continuousOn_const (c := (0 : ℝ))).congr fun s _ => by simp [M₅])
    change HasDerivAt (fun r => X₅.V 0 r (c + r))
      (-(M₅.ρV 0 (c + s) * X₅.V 0 s (c + s) * X₅.I s)) s
    have : (fun r => X₅.V 0 r (c + r)) = fun _ => G₅ (-c) := by ext r; simp [X₅]
    rw [this]; convert hasDerivAt_const s (G₅ (-c)) using 1; simp [M₅]

/-! ### Values of the population functionals -/

/-- `S = 5 + t`, `I = 4 + t`, `R = t + τ`, `V₀ = t + 2`, `V₁ = τ²`. -/
noncomputable def Y : Trajectory 2 where
  S := fun t => 5 + t
  I := fun t => 4 + t
  R := fun t τ => t + τ
  V := ![fun t _ => t + 2, fun _ τ => τ ^ 2]

theorem integral_Y_R : ∫ τ in (0 : ℝ)..4, τ * (1 + τ) = 88 / 3 := by
  rw [integral_of_deriv (F := fun τ => τ ^ 2 / 2 + τ ^ 3 / 3) (by norm_num) (fun x _ => ?_)
    (by fun_prop)]
  · norm_num
  · convert ((hasDerivAt_pow 2 x).div_const 2).fun_add ((hasDerivAt_pow 3 x).div_const 3) using 1
    norm_num
    ring

theorem integral_Y_V₁ : ∫ τ in (0 : ℝ)..3, (τ + 3) * τ ^ 2 = 189 / 4 := by
  rw [integral_of_deriv (F := fun τ => τ ^ 4 / 4 + τ ^ 3) (by norm_num) (fun x _ => ?_)
    (by fun_prop)]
  · norm_num
  · convert ((hasDerivAt_pow 4 x).div_const 4).fun_add (hasDerivAt_pow 3 x) using 1
    norm_num
    ring

theorem weightedSusceptibles_Y : M₁.weightedSusceptibles Y 1 = 1567 / 12 := by
  simp only [Model.weightedSusceptibles, M₁, Y, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [integral_Y_R, integral_Y_V₁]
  have h2 : ∫ x in (0 : ℝ)..2, 2 * x = 4 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  simp only [intervalIntegral.integral_mul_const, h2]
  norm_num

example : M₁.reproductionNumber Y 1 = 1567 / 132 := by
  rw [Model.reproductionNumber, weightedSusceptibles_Y]
  norm_num [M₁]

example : M₁.totalPopulation Y 1 = 38 := by
  simp only [Model.totalPopulation, M₁, Y, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id,
    integral_pow, smul_eq_mul]
  norm_num

/-! ### Non-solutions that fail one clause -/

theorem jump_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ∀ x ∈ Ioo a b, f x = 0)
    (h0 : f a ≠ 0) : ¬ ContinuousWithinAt f (Icc a b) a := by
  intro hc
  have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]; exact hc.mono Ioo_subset_Icc_self
  have h2 : Tendsto f (𝓝[>] a) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hab)
      fun x hx => (hf x hx).symm)
  exact h0 (tendsto_nhds_unique h1 h2)

theorem jump_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ∀ x ∈ Ioo a b, f x = 0)
    (h0 : f b ≠ 0) : ¬ ContinuousWithinAt f (Icc a b) b := by
  intro hc
  have h1 : Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab]; exact hc.mono Ioo_subset_Icc_self
  have h2 : Tendsto f (𝓝[<] b) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
      fun x hx => (hf x hx).symm)
  exact h0 (tendsto_nhds_unique h1 h2)

theorem mem_Icc_zero : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩

theorem mem_Icc_end : (3 / 2 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩

/-- `X₁` with one extra susceptible per unit time: only the susceptible equation fails. -/
noncomputable def N₁ : Trajectory 2 := { X₁ with S := fun t => S₁ t + kink t + t }

example : ¬ M₁.IsSolution p₁ (3 / 2) N₁ := by
  intro h
  have h1 := h.hasDerivWithinAt_S 0 mem_Icc_zero
  have h2 : HasDerivWithinAt N₁.S (-7 + 15 * 0 - 8 * 0 ^ 2 + 1) (Icc 0 (3 / 2)) 0 :=
    (((hasDerivAt_S₁ 0).fun_add (hasDerivAt_id' 0)).hasDerivWithinAt).congr
      (fun x hx => by simp [N₁, X₁, kink_eq_zero hx]) (by simp [N₁, X₁, kink_eq_zero mem_Icc_zero])
  have := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 3 / 2) 0 mem_Icc_zero).eq_deriv _ h1 h2
  simp [N₁, X₁, M₁, p₁, kink_eq_zero mem_Icc_zero, Fin.sum_univ_two] at this
  norm_num at this

/-- A model without infection, recovery, mortality or vaccines. -/
noncomputable def M₀ : Model 0 where
  ρS := 0
  θ := 0
  μ := 0
  TR := 5
  ρR := fun _ => 0
  T := ![]
  ρV := ![]

/-- `I(t) = t` in `M₀`: only the infected equation fails. -/
noncomputable def N₂ : Trajectory 0 where
  S := fun _ => 0
  I := fun t => t
  R := fun _ _ => 0
  V := ![]

example : ¬ M₀.IsSolution ![] 1 N₂ := by
  intro h
  have h1 := h.hasDerivWithinAt_I 0 ⟨le_rfl, zero_le_one⟩
  have h2 : HasDerivWithinAt N₂.I 1 (Icc 0 1) 0 := (hasDerivAt_id' 0).hasDerivWithinAt
  have := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1 h2
  simp [N₂, M₀] at this

/-- `X₁` with one more recovered individual at every age: only the recovered boundary
condition fails. -/
noncomputable def N₃ : Trajectory 2 :=
  { X₁ with S := fun t => S₁ t + kink t + t, R := fun t τ => max (τ - t) 0 ^ 2 + 1 }

example : ¬ M₁.IsSolution p₁ (3 / 2) N₃ := by
  intro h
  have := h.transport_R.boundary 1 one_pos (by norm_num)
  simp [N₃, X₁, M₁, kink_eq_zero (⟨zero_le_one, by norm_num⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) (3 / 2))]
    at this

/-- `X₁` with one more individual dosed with the first vaccine at every age: only that
vaccine's boundary condition fails. -/
noncomputable def N₄ : Trajectory 2 :=
  { X₁ with S := fun t => S₁ t + kink t + t,
            V := ![fun t τ => (t - τ) ^ 2 + 1, fun t τ => (t - τ) ^ 3] }

example : ¬ M₁.IsSolution p₁ (3 / 2) N₄ := by
  intro h
  have := (h.transport_V 0).boundary 1 one_pos (by norm_num)
  simp [N₄, p₁] at this

/-- The first dosing rate of `X₁` with an extra dose at time `0` only. -/
noncomputable def pz : Fin 2 → ℝ → ℝ := ![fun t => t ^ 2 + if t = 0 then 1 else 0, fun t => t ^ 3]

example : ¬ M₁.IsSolution pz (3 / 2) X₁ := by
  intro h
  have h1 := h.hasDerivWithinAt_S 0 mem_Icc_zero
  have h2 := isSolution_X₁.hasDerivWithinAt_S 0 mem_Icc_zero
  have := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 3 / 2) 0 mem_Icc_zero).eq_deriv _ h1 h2
  simp [pz, p₁, Fin.sum_univ_two] at this

/-- `X₁` with one extra susceptible at time `3/2` only: only the susceptible equation fails, at
time `3/2`. -/
noncomputable def N₆ : Trajectory 2 :=
  { X₁ with S := fun t => S₁ t + kink t + if t = 3 / 2 then 1 else 0 }

example : ¬ M₁.IsSolution p₁ (3 / 2) N₆ := by
  intro h
  refine jump_right (f := fun t => N₆.S t - X₁.S t) (by norm_num) (fun x hx => ?_) ?_
    (((h.hasDerivWithinAt_S (3 / 2) mem_Icc_end).continuousWithinAt).sub
      (isSolution_X₁.hasDerivWithinAt_S (3 / 2) mem_Icc_end).continuousWithinAt)
  · simp [N₆, X₁, hx.2.ne]
  · simp [N₆, X₁]

/-- `M₁` without infectivity, recovery, or reinfection. -/
noncomputable def M₁z : Model 2 :=
  { M₁ with ρS := 0, θ := 0, ρR := (fun _ => 0), ρV := ![fun _ => 0, fun _ => 0] }

/-- `X₁` with one infected individual at time `0` only: only the infected equation fails, at
time `0`. -/
noncomputable def N₇ : Trajectory 2 := { X₁ with I := fun t => kink t + if t = 0 then 1 else 0 }

example : ¬ M₁z.IsSolution p₁ (3 / 2) N₇ := by
  intro h
  refine jump_left (by norm_num) (fun x hx => ?_) ?_
    (h.hasDerivWithinAt_I 0 mem_Icc_zero).continuousWithinAt
  · simp [N₇, kink_eq_zero ⟨hx.1.le, hx.2.le⟩, hx.1.ne']
  · simp [N₇, kink_eq_zero mem_Icc_zero]

/-- `X₁` with one infected individual at time `3/2` only: only the infected equation fails, at
time `3/2`. -/
noncomputable def N₈ : Trajectory 2 :=
  { X₁ with I := fun t => kink t + if t = 3 / 2 then 1 else 0 }

example : ¬ M₁z.IsSolution p₁ (3 / 2) N₈ := by
  intro h
  refine jump_right (by norm_num) (fun x hx => ?_) ?_
    (h.hasDerivWithinAt_I (3 / 2) mem_Icc_end).continuousWithinAt
  · simp [N₈, kink_eq_zero ⟨hx.1.le, hx.2.le⟩, hx.2.ne]
  · simp [N₈, kink_eq_zero mem_Icc_end]


end DomainsTest.Biology.Epidemiology.TimeSinceImmunizationSIR
