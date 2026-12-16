/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InformationVaccinationFinalSize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for `Domains.Biology.Epidemiology.InformationVaccinationFinalSize`

* `incidence` is evaluated by unfolding, with distinct values of `β`, `S`, `ρ` and `I`.
* An explicit solution of the model with nonzero incidence, nonzero and unequal recovery and
  death kernels and a nonconstant vaccination propensity: with `u(t) = e^{-t/2}`,
  `S = 1 + 2u`, `I = 2 - u²`, `ρ = 1 - 3u / ((1 + 2u)(2 - u²))`, `R = (2/3)(1 - u)²`,
  `D = (1/3)(1 - u)²`, `β = 1/3`, `r(s) = e^{-s}/3`, `d(s) = e^{-s}/6`, the information index
  `m = id` and a propensity `P` with `P(I(t)) = 1/2 - u/(1 + 2u) + u²/(2 - u²)` for `t ≥ 0`. Its
  incidence is `J = u`. Each field of `IsSolution` is checked by unfolding, and the main results
  are applied to it with `k = 1/6` and `S_f = 1`.
* The same functions with the information index `m(x) = x + 1` and the propensity
  `x ↦ P(x - 1)` also solve the model, so `m` and `P` enter only through `P(m(I))`.
* Negative examples, each failing one clause: a doubled propensity (vaccination equation),
  recovered individuals that follow the death curve (recovery equation), and, for `β = 0`,
  constant `S` and `I` and `ρ(t) = 1 - e^{-t}/2`, kernels of total mass `2` (cohort condition), a
  negative recovery kernel, the kernel `s ↦ s⁻¹`, which is not integrable and whose cohort
  integrals are Lean's `0`, and a vaccinated proportion that jumps at `0` (continuity from the
  right). Swapped kernels break both the recovery and the death equations.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.InformationVaccinationFinalSize

open Domains.Biology.Epidemiology.InformationVaccinationFinalSize
open Real Set MeasureTheory Filter
open scoped Topology

/-! ### The incidence -/

/-- Unfolding the incidence: `β S (1 - ρ) I = 2 · 3 · (3/4) · 5 = 45/2`. -/
theorem incidence_eval : incidence 2 (fun _ => 3) (fun _ => 1 / 4) (fun _ => 5) 0 = 45 / 2 := by
  norm_num [incidence]

/-- The incidence is not `β S ρ I = 15/2` (vaccinated infected) nor `β S I = 30` (no
vaccination). -/
theorem incidence_eval_ne :
    incidence 2 (fun _ => 3) (fun _ => 1 / 4) (fun _ => 5) 0 ≠ 15 / 2 ∧
      incidence 2 (fun _ => 3) (fun _ => 1 / 4) (fun _ => 5) 0 ≠ 30 := by
  rw [incidence_eval]
  norm_num

/-! ### An explicit solution -/

/-- `u(t) = e^{-t/2}`. -/
noncomputable def u (t : ℝ) : ℝ := exp (-(t / 2))

/-- Susceptibles `S = 1 + 2u`. -/
noncomputable def susc (t : ℝ) : ℝ := 1 + 2 * u t

/-- Infectives `I = 2 - u²`. -/
noncomputable def infd (t : ℝ) : ℝ := 2 - u t * u t

/-- Vaccinated proportion `ρ = 1 - 3u / ((1 + 2u)(2 - u²))`. -/
noncomputable def vacc (t : ℝ) : ℝ := 1 - 3 * u t / ((1 + 2 * u t) * (2 - u t * u t))

/-- Recovered `R = (2/3)(1 - u)²`. -/
noncomputable def recd (t : ℝ) : ℝ := 2 / 3 * ((1 - u t) * (1 - u t))

/-- Dead `D = (1/3)(1 - u)²`. -/
noncomputable def dead (t : ℝ) : ℝ := 1 / 3 * ((1 - u t) * (1 - u t))

/-- Recovery kernel `r(s) = e^{-s}/3`. -/
noncomputable def rker (s : ℝ) : ℝ := exp (-s) / 3

/-- Death kernel `d(s) = e^{-s}/6`. -/
noncomputable def dker (s : ℝ) : ℝ := exp (-s) / 6

/-- Vaccination propensity `P(x) = 1/2 - √(2 - x)/(1 + 2√(2 - x)) + (2 - x)/max x 1`. -/
noncomputable def prop (x : ℝ) : ℝ :=
  1 / 2 - √(2 - x) / (1 + 2 * √(2 - x)) + (2 - x) / max x 1

/-- `u > 0`. -/
theorem u_pos (t : ℝ) : 0 < u t := exp_pos _

/-- `u ≤ 1` for `t ≥ 0`. -/
theorem u_le_one {t : ℝ} (ht : 0 ≤ t) : u t ≤ 1 := exp_le_one_iff.2 (by linarith)

/-- `u(0) = 1`. -/
theorem u_zero : u 0 = 1 := by simp [u]

/-- `u` is continuous. -/
theorem continuous_u : Continuous u := by
  unfold u
  fun_prop

/-- `e^{-t} = u(t)²`. -/
theorem exp_neg_eq (t : ℝ) : exp (-t) = u t * u t := by
  rw [u, ← exp_add]
  congr 1
  ring

/-- `u' = -u/2`. -/
theorem hasDerivAt_u (t : ℝ) : HasDerivAt u (-(u t / 2)) t := by
  change HasDerivAt (fun x => exp (-(x / 2))) _ t
  convert ((hasDerivAt_id' t).div_const 2).fun_neg.exp using 1
  simp only [u]
  ring

/-- For `t ≥ 0`, `I(t) ≥ 1`. -/
theorem one_le_infd {t : ℝ} (ht : 0 ≤ t) : 1 ≤ infd t := by
  have h1 := u_le_one ht
  have h0 := u_pos t
  simp only [infd]
  nlinarith

/-- The incidence of the explicit solution is `u` for `t ≥ 0`. -/
theorem incidence_eq {t : ℝ} (ht : 0 ≤ t) : incidence (1 / 3) susc vacc infd t = u t := by
  have h1 := one_le_infd ht
  have h0 := u_pos t
  have hS : 1 + 2 * u t ≠ 0 := by linarith
  have hI : 2 - u t * u t ≠ 0 := by
    simp only [infd] at h1
    linarith
  have hI2 : 2 - u t ^ 2 ≠ 0 := by
    simp only [infd] at h1
    nlinarith
  simp only [incidence, susc, vacc, infd, sub_sub_cancel]
  field_simp

/-- Convolution of the kernel `e^{-s}/a` with the incidence:
`∫₀ᵗ e^{-(t - ζ)}/a · J(ζ) dζ = (2/a)(u(t) - u(t)²)`. -/
theorem conv_eq (a : ℝ) (ha : a ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ζ in 0..t, exp (-(t - ζ)) / a * incidence (1 / 3) susc vacc infd ζ =
      2 / a * (u t - u t * u t) := by
  rw [intervalIntegral.integral_congr (g := fun ζ => exp (-(t - ζ)) / a * u ζ) fun ζ hζ => by
    rw [uIcc_of_le ht] at hζ
    simp only [incidence_eq hζ.1]]
  have hderiv : ∀ ζ ∈ uIcc 0 t, HasDerivAt (fun x => 2 / a * exp (-(t - x)) * u x)
      (exp (-(t - ζ)) / a * u ζ) ζ := fun ζ _ => by
    have := (((hasDerivAt_id' ζ).const_sub t).fun_neg.exp.const_mul (2 / a)).fun_mul
      (hasDerivAt_u ζ)
    convert this using 1
    field_simp
    ring
  have hc : Continuous fun ζ => exp (-(t - ζ)) / a * u ζ := by
    have := continuous_u
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 t)]
  simp only [sub_self, neg_zero, exp_zero, sub_zero, u_zero]
  rw [exp_neg_eq]
  ring

/-- The kernel `e^{-s}/a` is integrable on `[0, ∞)`. -/
theorem integrableOn_exp_neg_div (a : ℝ) : IntegrableOn (fun s => exp (-s) / a) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_neg_Ioi 0).div_const a

/-- `∫_ζ^{t₀} e^{-(ξ - ζ)} c dξ ≤ c` for `c ≥ 0`. -/
theorem integral_exp_neg_le {c ζ t₀ : ℝ} (hc : 0 ≤ c) :
    ∫ ξ in ζ..t₀, exp (-(ξ - ζ)) * c ≤ c := by
  have hderiv : ∀ ξ ∈ uIcc ζ t₀, HasDerivAt (fun x => -(c * exp (-(x - ζ))))
      (exp (-(ξ - ζ)) * c) ξ := fun ξ _ => by
    have := (((hasDerivAt_id' ξ).sub_const ζ).fun_neg.exp.const_mul c).fun_neg
    convert this using 1
    ring
  have hcont : Continuous fun ξ => exp (-(ξ - ζ)) * c := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [sub_self, neg_zero, exp_zero, mul_one]
  nlinarith [exp_pos (-(t₀ - ζ))]

/-- The kernels `r(s) = e^{-s}/3` and `d(s) = e^{-s}/6` satisfy the cohort condition. -/
theorem cohort_rker_dker (ζ t₀ : ℝ) (_h : ζ < t₀) :
    ∫ ξ in ζ..t₀, (rker (ξ - ζ) + dker (ξ - ζ)) ≤ 1 := by
  have := integral_exp_neg_le (c := 1 / 2) (ζ := ζ) (t₀ := t₀) (by norm_num)
  calc ∫ ξ in ζ..t₀, (rker (ξ - ζ) + dker (ξ - ζ)) = ∫ ξ in ζ..t₀, exp (-(ξ - ζ)) * (1 / 2) :=
        intervalIntegral.integral_congr fun ξ _ => by
          simp only [rker, dker]
          ring
    _ ≤ 1 := by linarith

/-- `S' = -J` for the explicit solution. -/
theorem hasDerivAt_susc {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt susc (-incidence (1 / 3) susc vacc infd t) t := by
  rw [incidence_eq ht]
  change HasDerivAt (fun x => 1 + 2 * u x) _ t
  convert ((hasDerivAt_u t).const_mul 2).const_add 1 using 1
  ring

/-- `I' = J - ∫ r J - ∫ d J` for the explicit solution. -/
theorem hasDerivAt_infd {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt infd (incidence (1 / 3) susc vacc infd t -
      (∫ ζ in 0..t, rker (t - ζ) * incidence (1 / 3) susc vacc infd ζ) -
        ∫ ζ in 0..t, dker (t - ζ) * incidence (1 / 3) susc vacc infd ζ) t := by
  rw [incidence_eq ht]
  simp only [rker, dker]
  rw [conv_eq 3 (by norm_num) ht, conv_eq 6 (by norm_num) ht]
  change HasDerivAt (fun x => 2 - u x * u x) _ t
  convert ((hasDerivAt_u t).fun_mul (hasDerivAt_u t)).const_sub 2 using 1
  ring

/-- `R' = ∫ r J` for the explicit solution. -/
theorem hasDerivAt_recd {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt recd (∫ ζ in 0..t, rker (t - ζ) * incidence (1 / 3) susc vacc infd ζ) t := by
  simp only [rker]
  rw [conv_eq 3 (by norm_num) ht]
  change HasDerivAt (fun x => 2 / 3 * ((1 - u x) * (1 - u x))) _ t
  convert (((hasDerivAt_u t).const_sub 1).fun_mul ((hasDerivAt_u t).const_sub 1)).const_mul
    (2 / 3) using 1
  ring

/-- `D' = ∫ d J` for the explicit solution. -/
theorem hasDerivAt_dead {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt dead (∫ ζ in 0..t, dker (t - ζ) * incidence (1 / 3) susc vacc infd ζ) t := by
  simp only [dker]
  rw [conv_eq 6 (by norm_num) ht]
  change HasDerivAt (fun x => 1 / 3 * ((1 - u x) * (1 - u x))) _ t
  convert (((hasDerivAt_u t).const_sub 1).fun_mul ((hasDerivAt_u t).const_sub 1)).const_mul
    (1 / 3) using 1
  ring

/-- `P(I(t)) = 1/2 - u/(1 + 2u) + u²/(2 - u²)` for `t ≥ 0`. -/
theorem prop_infd {t : ℝ} (ht : 0 ≤ t) :
    prop (id (infd t)) = 1 / 2 - u t / (1 + 2 * u t) + u t * u t / (2 - u t * u t) := by
  have h1 := one_le_infd ht
  have hsq : 2 - infd t = u t * u t := by
    simp only [infd]
    ring
  simp only [id, prop, hsq, Real.sqrt_mul_self (u_pos t).le, max_eq_left h1]
  simp only [infd]

/-- `P(I(t)) ≥ 1/6` for `t ≥ 0`. -/
theorem prop_infd_ge {t : ℝ} (ht : 0 ≤ t) : 1 / 6 ≤ prop (id (infd t)) := by
  rw [prop_infd ht]
  have h0 := u_pos t
  have h1 := u_le_one ht
  have hI : 0 < 2 - u t * u t := by nlinarith
  have hq : u t / (1 + 2 * u t) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hr : 0 ≤ u t * u t / (2 - u t * u t) := div_nonneg (by positivity) hI.le
  linarith

/-- `ρ' = P(m(I)) (1 - ρ)` for the explicit solution. -/
theorem hasDerivAt_vacc {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt vacc (prop (id (infd t)) * (1 - vacc t)) t := by
  rw [prop_infd ht]
  have h0 := u_pos t
  have h1 := u_le_one ht
  have hS : 1 + 2 * u t ≠ 0 := by linarith
  have hI : 2 - u t * u t ≠ 0 := by nlinarith
  have hI2 : 2 - u t ^ 2 ≠ 0 := by nlinarith
  have hD : (1 + 2 * u t) * (2 - u t * u t) ≠ 0 := mul_ne_zero hS hI
  change HasDerivAt (fun x => 1 - 3 * u x / ((1 + 2 * u x) * (2 - u x * u x))) _ t
  convert (((hasDerivAt_u t).const_mul 3).fun_div
    ((((hasDerivAt_u t).const_mul 2).const_add 1).fun_mul
    (((hasDerivAt_u t).fun_mul (hasDerivAt_u t)).const_sub 2)) hD).const_sub 1 using 1
  simp only [vacc]
  field_simp
  ring

/-- The explicit solution solves the model. -/
theorem isSolution_explicit :
    IsSolution (1 / 3) rker dker prop id susc infd recd dead vacc where
  recovery_nonneg s _ := div_nonneg (exp_pos _).le (by norm_num)
  death_nonneg s _ := div_nonneg (exp_pos _).le (by norm_num)
  integrableOn_recovery := integrableOn_exp_neg_div 3
  integrableOn_death := integrableOn_exp_neg_div 6
  cohort_le_one := cohort_rker_dker
  hasDerivAt_susceptible t ht := hasDerivAt_susc ht.le
  hasDerivAt_infected t ht := hasDerivAt_infd ht.le
  hasDerivAt_recovered t ht := hasDerivAt_recd ht.le
  hasDerivAt_dead t ht := hasDerivAt_dead ht.le
  hasDerivAt_vaccinated t ht := hasDerivAt_vacc ht.le
  continuousWithinAt_susceptible :=
    ((continuous_const.add (continuous_const.mul continuous_u)).continuousAt).continuousWithinAt
  continuousWithinAt_infected :=
    ((continuous_const.sub (continuous_u.mul continuous_u)).continuousAt).continuousWithinAt
  continuousWithinAt_recovered := (hasDerivAt_recd le_rfl).continuousAt.continuousWithinAt
  continuousWithinAt_dead := (hasDerivAt_dead le_rfl).continuousAt.continuousWithinAt
  continuousWithinAt_vaccinated := (hasDerivAt_vacc le_rfl).continuousAt.continuousWithinAt

/-- The propensity of the explicit solution is continuous. -/
theorem continuous_prop : Continuous prop := by
  have hs : Continuous fun x : ℝ => √(2 - x) := by fun_prop
  have hden : Continuous fun x : ℝ => 1 + 2 * √(2 - x) := by fun_prop
  have hq : Continuous fun x : ℝ => √(2 - x) / (1 + 2 * √(2 - x)) :=
    hs.div hden fun x => by positivity
  have hm : Continuous fun x : ℝ => max x 1 := by fun_prop
  have hq2 : Continuous fun x : ℝ => (2 - x) / max x 1 :=
    (by fun_prop : Continuous fun x : ℝ => 2 - x).div hm fun x => by
      have := le_max_right x 1
      positivity
  unfold prop
  exact (continuous_const.sub hq).add hq2

/-- `S(t) → 1` for the explicit solution. -/
theorem tendsto_susc : Tendsto susc atTop (𝓝 1) := by
  have hu : Tendsto u atTop (𝓝 0) := by
    have := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    exact this
  change Tendsto (fun x => 1 + 2 * u x) atTop (𝓝 1)
  simpa using (hu.const_mul 2).const_add 1

/-- The explicit solution starts at `S(0) = 3`, `I(0) = 1`, `ρ(0) = 0`. -/
theorem initial_values : susc 0 = 3 ∧ infd 0 = 1 ∧ vacc 0 = 0 := by
  simp only [susc, infd, vacc, u_zero]
  norm_num

/-- The final-size bound applied to the explicit solution with `k = 1/6` and `S_f = 1`:
`log 3 ≤ (1/3)(1 - 0)/(1/6) (1 + 3 - 1) = 6`. -/
theorem log_div_le_explicit :
    0 < (1 : ℝ) ∧ Real.log (susc 0 / 1) ≤ 1 / 3 * (1 - vacc 0) / (1 / 6) * (infd 0 + susc 0 - 1) :=
  isSolution_explicit.log_div_le continuous_prop continuous_id (by norm_num)
    (by rw [initial_values.1]; norm_num) (by rw [initial_values.2.1]; norm_num)
    (by rw [initial_values.2.2]; norm_num) (by norm_num) (fun t ht => prop_infd_ge ht)
    tendsto_susc

/-- The surviving fraction `S_f / S(0) = 1/3` of the explicit solution is at least the root
`x*` for `Λ = (1/3)(1 - 0) · 3 / (1/6) = 6` and `ι = 1/3`. -/
theorem logAffineRoot_le_explicit :
    Real.logAffineRoot (1 / 3 * (1 - vacc 0) * susc 0 / (1 / 6)) (1 + infd 0 / susc 0) ≤
      1 / susc 0 :=
  (isSolution_explicit.logAffineRoot_le_div continuous_prop continuous_id (by norm_num)
    (by rw [initial_values.1]; norm_num) (by rw [initial_values.2.1]; norm_num)
    (by rw [initial_values.2.2]; norm_num) (by norm_num) (fun t ht => prop_infd_ge ht)
    tendsto_susc).1

/-! ### Negative examples -/

/-- `0 < 1 - ρ(t)` for the explicit solution at `t ≥ 0`. -/
theorem one_sub_vacc_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 - vacc t := by
  have h0 := u_pos t
  have h1 := u_le_one ht
  have hI : 0 < 2 - u t * u t := by nlinarith
  simp only [vacc, sub_sub_cancel]
  positivity

/-- A doubled propensity breaks the vaccination equation. -/
theorem not_isSolution_double_prop :
    ¬ IsSolution (1 / 3) rker dker (fun x => 2 * prop x) id susc infd recd dead vacc := by
  intro h
  have h1 := (h.hasDerivAt_vaccinated 1 one_pos).unique (hasDerivAt_vacc zero_le_one)
  have hp := prop_infd_ge (t := 1) zero_le_one
  have hv := one_sub_vacc_pos (t := 1) zero_le_one
  simp only [id] at h1 hp
  nlinarith [mul_pos (by linarith : (0 : ℝ) < prop (infd 1)) hv]

/-- Swapping the recovery and death kernels breaks the recovery (and the death) equation. -/
theorem not_isSolution_swapped :
    ¬ IsSolution (1 / 3) dker rker prop id susc infd recd dead vacc := by
  intro h
  have h1 := (h.hasDerivAt_recovered 1 one_pos).unique (hasDerivAt_recd zero_le_one)
  simp only [rker, dker] at h1
  rw [conv_eq 6 (by norm_num) zero_le_one, conv_eq 3 (by norm_num) zero_le_one] at h1
  have h0 := u_pos 1
  have hlt : u 1 < 1 := exp_lt_one_iff.2 (by norm_num)
  nlinarith [mul_pos h0 (sub_pos.2 hlt)]

/-- Recovered individuals that follow the death curve `(1/3)(1 - u)²` break only the recovery
equation. -/
theorem not_isSolution_recovered_dead :
    ¬ IsSolution (1 / 3) rker dker prop id susc infd dead dead vacc := by
  intro h
  have h1 := (h.hasDerivAt_recovered 1 one_pos).unique (hasDerivAt_dead zero_le_one)
  simp only [rker, dker] at h1
  rw [conv_eq 3 (by norm_num) zero_le_one, conv_eq 6 (by norm_num) zero_le_one] at h1
  have h0 := u_pos 1
  have hlt : u 1 < 1 := exp_lt_one_iff.2 (by norm_num)
  nlinarith [mul_pos h0 (sub_pos.2 hlt)]

/-- `ρ(t) = 1 - e^{-t}/2` solves `ρ' = 1 · (1 - ρ)`. -/
theorem hasDerivAt_decay (t : ℝ) :
    HasDerivAt (fun t => 1 - exp (-t) / 2) ((fun _ => (1 : ℝ)) (id 2) * (1 - (1 - exp (-t) / 2)))
      t := by
  convert (((hasDerivAt_id' t).fun_neg.exp).div_const 2).const_sub 1 using 1
  ring

/-- With `β = 0`, constant `S = 3` and `I = 2`, `R = D = 0` and `ρ(t) = 1 - e^{-t}/2`, every
equation of the model holds, whatever the kernels: only the kernel conditions remain. -/
theorem isSolution_decay_iff {r d : ℝ → ℝ} :
    IsSolution 0 r d (fun _ => 1) id (fun _ => 3) (fun _ => 2) (fun _ => 0) (fun _ => 0)
        (fun t => 1 - exp (-t) / 2) ↔
      (∀ s, 0 ≤ s → 0 ≤ r s) ∧ (∀ s, 0 ≤ s → 0 ≤ d s) ∧ IntegrableOn r (Ici 0) ∧
        IntegrableOn d (Ici 0) ∧
          ∀ ζ t₀, ζ < t₀ → ∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ)) ≤ 1 := by
  constructor
  · intro h
    exact ⟨h.recovery_nonneg, h.death_nonneg, h.integrableOn_recovery, h.integrableOn_death,
      h.cohort_le_one⟩
  · rintro ⟨hr, hd, hri, hdi, hc⟩
    have hz : ∀ t : ℝ, incidence 0 (fun _ => 3) (fun t => 1 - exp (-t) / 2) (fun _ => 2) t = 0 :=
      fun t => by simp [incidence]
    refine ⟨hr, hd, hri, hdi, hc, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_,
      fun t _ => hasDerivAt_decay t, continuousWithinAt_const, continuousWithinAt_const,
      continuousWithinAt_const, continuousWithinAt_const,
      (Continuous.continuousWithinAt (by fun_prop))⟩
    · simpa [hz] using hasDerivAt_const t (3 : ℝ)
    · simpa [hz] using hasDerivAt_const t (2 : ℝ)
    · simpa [hz] using hasDerivAt_const t (0 : ℝ)
    · simpa [hz] using hasDerivAt_const t (0 : ℝ)

/-- Kernels `r = d = e^{-s}` of total mass `2` break the cohort condition:
`∫₀¹ 2 e^{-ξ} dξ = 2(1 - e⁻¹) > 1`. -/
theorem not_isSolution_mass_two :
    ¬ IsSolution 0 (fun s => exp (-s)) (fun s => exp (-s)) (fun _ => 1) id (fun _ => 3)
      (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun t => 1 - exp (-t) / 2) := by
  intro h
  have h1 := h.cohort_le_one 0 1 one_pos
  have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => -(2 * exp (-x)))
      (exp (-(ξ - 0)) + exp (-(ξ - 0))) ξ := fun ξ _ => by
    convert ((hasDerivAt_id' ξ).fun_neg.exp.const_mul 2).fun_neg using 1
    simp only [sub_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun ξ : ℝ => exp (-(ξ - 0)) + exp (-(ξ - 0))).intervalIntegrable
      _ _)] at h1
  have he : exp (-1 : ℝ) < 1 / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    have := add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  simp only [neg_zero, exp_zero] at h1
  linarith

/-- A negative recovery kernel `-e^{-s}/2`, with death kernel `3e^{-s}/2` so that the cohort
condition holds, breaks only the nonnegativity of the recovery kernel. -/
theorem not_isSolution_negative_kernel :
    ¬ IsSolution 0 (fun s => -(exp (-s) / 2)) (fun s => 3 * (exp (-s) / 2)) (fun _ => 1) id
      (fun _ => 3) (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun t => 1 - exp (-t) / 2) := by
  intro h
  have := h.recovery_nonneg 0 le_rfl
  simp at this
  linarith [exp_pos (0 : ℝ)]

/-- The kernels `-e^{-s}/2` and `3e^{-s}/2` satisfy every other kernel condition. -/
theorem negative_kernel_other_conditions :
    (∀ s, 0 ≤ s → 0 ≤ 3 * (exp (-s) / 2)) ∧ IntegrableOn (fun s => -(exp (-s) / 2)) (Ici 0) ∧
      IntegrableOn (fun s => 3 * (exp (-s) / 2)) (Ici 0) ∧
        ∀ ζ t₀, ζ < t₀ →
          ∫ ξ in ζ..t₀, (-(exp (-(ξ - ζ)) / 2) + 3 * (exp (-(ξ - ζ)) / 2)) ≤ 1 := by
  refine ⟨fun s _ => by positivity, (integrableOn_exp_neg_div 2).neg,
    (integrableOn_exp_neg_div 2).const_mul 3, fun ζ t₀ h => ?_⟩
  have := integral_exp_neg_le (c := 1) (ζ := ζ) (t₀ := t₀) zero_le_one
  calc ∫ ξ in ζ..t₀, (-(exp (-(ξ - ζ)) / 2) + 3 * (exp (-(ξ - ζ)) / 2))
        = ∫ ξ in ζ..t₀, exp (-(ξ - ζ)) * 1 := intervalIntegral.integral_congr fun ξ _ => by ring
    _ ≤ 1 := this

/-- The kernel `s ↦ s⁻¹` is nonnegative on `[0, ∞)`, and its cohort integrals are Lean's `0`
(it is not integrable near `0`), but it is not integrable on `[0, ∞)`. -/
theorem not_isSolution_inv_kernel :
    ¬ IsSolution 0 (fun s => s⁻¹) (fun _ => 0) (fun _ => 1) id (fun _ => 3) (fun _ => 2)
      (fun _ => 0) (fun _ => 0) (fun t => 1 - exp (-t) / 2) := by
  intro h
  have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact h.integrableOn_recovery.mono_set Icc_subset_Ici_self
  rcases intervalIntegrable_inv_iff.1 hi with h01 | h01
  · norm_num at h01
  · exact h01 (by simp)

/-- The cohort integrals of `s ↦ s⁻¹` (with death kernel `0`) are `0`. -/
theorem cohort_inv_kernel (ζ t₀ : ℝ) (h : ζ < t₀) :
    ∫ ξ in ζ..t₀, ((ξ - ζ)⁻¹ + (fun _ => (0 : ℝ)) (ξ - ζ)) = 0 := by
  simp only [add_zero]
  refine intervalIntegral.integral_undef fun hi => ?_
  rcases intervalIntegrable_sub_inv_iff.1 hi with h1 | h1
  · exact h.ne h1
  · exact h1 (left_mem_uIcc)

/-- The information index enters through `P(m(I))`: with `m(x) = x + 1` and `P(x) = prop(x - 1)`
the explicit functions still solve the model. -/
theorem isSolution_shifted_index :
    IsSolution (1 / 3) rker dker (fun x => prop (x - 1)) (fun x => x + 1) susc infd recd dead
      vacc :=
  { isSolution_explicit with
    hasDerivAt_vaccinated := fun t ht => by
      simpa using hasDerivAt_vacc ht.le }

/-- A vaccinated proportion that jumps at `0` (`ρ(0) = 0`, `ρ(t) = 1 - e^{-t}/2` for `t ≠ 0`)
satisfies every equation for `t > 0` but is not continuous from the right at `0`. -/
theorem not_isSolution_jump :
    ¬ IsSolution 0 rker dker (fun _ => 1) id (fun _ => 3) (fun _ => 2) (fun _ => 0) (fun _ => 0)
      (fun t => if t = 0 then 0 else 1 - exp (-t) / 2) := by
  intro h
  have hc := h.continuousWithinAt_vaccinated
  have hlim : Tendsto (fun t : ℝ => 1 - exp (-t) / 2) (𝓝[Ici 0] 0)
      (𝓝 (1 - exp (-0) / 2)) := by
    have : Continuous fun t : ℝ => 1 - exp (-t) / 2 := by fun_prop
    exact (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
  have h1 : Tendsto (fun t : ℝ => if t = 0 then 0 else 1 - exp (-t) / 2) (𝓝[Ioi 0] 0)
      (𝓝 (if (0 : ℝ) = 0 then 0 else 1 - exp (-0) / 2)) :=
    hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : Tendsto (fun t : ℝ => if t = 0 then 0 else 1 - exp (-t) / 2) (𝓝[Ioi 0] 0)
      (𝓝 (1 - exp (-0) / 2)) := by
    refine (hlim.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ne_of_gt ht]
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-- The jumping proportion of `not_isSolution_jump` satisfies the vaccination equation for
`t > 0`. -/
theorem jump_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => if t = 0 then 0 else 1 - exp (-t) / 2)
      ((fun _ => (1 : ℝ)) (id 2) * (1 - (if t = 0 then 0 else 1 - exp (-t) / 2))) t := by
  have heq : (fun t : ℝ => if t = 0 then 0 else 1 - exp (-t) / 2) =ᶠ[𝓝 t]
      fun t => 1 - exp (-t) / 2 := by
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [ne_of_gt hx]
  simp only [ne_of_gt ht, ite_false]
  exact (hasDerivAt_decay t).congr_of_eventuallyEq heq

end DomainsTest.Biology.Epidemiology.InformationVaccinationFinalSize
