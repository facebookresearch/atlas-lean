/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InfectionRateFeedback
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Tests for restriction feedback on infections and hospital occupancy.

* Two types with fractions `f = (1/4, 3/4)` and activities `r = (2, 6)`: `E[r] = 5`,
  `E[r²] = 28`, `R₀ = 42 / 5` at `σ = 3`, `γ = 2`, `Ĩ = 16` for `I = (5, 1)`.
* The optimal constant reproduction number `1 + log (e⁶) / 6 = 2`; constant and exponential
  edge solutions, and a constant path that is not one.
* The delayed restriction in both branches, the equilibrium `Ĩ⋆ = 6` at `R₀ = 2`, `σ = 1`,
  `λ_C = 3`, the feedback field, a decaying clamped solution, and a path that solves the
  equation without delay but not with delay `1`.
* The delay transforms of total mass `1`.
* The occupancy restriction in its three regimes, the three compartment fields, an explicit
  equilibrium of the hospital-controlled model (`R₀ = 5`) and its constant solution, and a
  non-equilibrium.
* A time-varying solution of the hospital-controlled model (decaying occupancies, a restriction
  that changes in time), and states that fail exactly one of the hospital equation, the ICU
  equation and continuity.
* States that fail exactly one equilibrium balance, and both delay transforms unfolded at
  `z = 1`. -/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.InfectionRateFeedback

open Domains.Biology.Epidemiology.InfectionRateFeedback

/-! ### Activity moments -/

/-- `E[r] = 1/4 · 2 + 3/4 · 6 = 5`. -/
example : meanActivity ![(1 / 4 : ℝ), 3 / 4] ![2, 6] = 5 := by
  norm_num [meanActivity, Fin.sum_univ_two]

/-- `E[r²] = 1/4 · 4 + 3/4 · 36 = 28`, not `E[r] ^ 2 = 25`. -/
example : secondActivityMoment ![(1 / 4 : ℝ), 3 / 4] ![2, 6] = 28 ∧
    secondActivityMoment ![(1 / 4 : ℝ), 3 / 4] ![2, 6] ≠
      meanActivity ![(1 / 4 : ℝ), 3 / 4] ![2, 6] ^ 2 := by
  norm_num [secondActivityMoment, meanActivity, Fin.sum_univ_two]

/-- `R₀ = (3 / 2) (28 / 5) = 42 / 5`, not `(2 / 3) (28 / 5)`. -/
example : basicReproductionNumber 3 2 ![(1 / 4 : ℝ), 3 / 4] ![2, 6] = 42 / 5 ∧
    basicReproductionNumber 2 3 ![(1 / 4 : ℝ), 3 / 4] ![2, 6] ≠ 42 / 5 := by
  norm_num [basicReproductionNumber, secondActivityMoment, meanActivity, Fin.sum_univ_two]

/-- `Ĩ = 2 · 5 + 6 · 1 = 16`, not `∑ Iᵢ = 6`. -/
example : weightedInfected ![(2 : ℝ), 6] ![5, 1] = 16 := by
  norm_num [weightedInfected, Fin.sum_univ_two]

/-! ### Cost-optimal constant reproduction number -/

/-- `1 + log (e⁶ / 1) / (2 · 3) = 2`; swapping the levels gives `0`. -/
example : constantReproduction 2 3 1 (exp 6) = 2 ∧ constantReproduction 2 3 (exp 6) 1 = 0 := by
  constructor
  · norm_num [constantReproduction]
  · rw [constantReproduction, one_div, log_inv, log_exp]
    norm_num

/-- With `ρ ≡ R₀` the level stays constant. -/
example : IsEdgeSolution 1 4 (fun _ => 4) (fun _ => 5) 7 := by
  refine ⟨?_, fun t _ => ?_⟩ <;> norm_num

/-- With `ρ ≡ 2` and `R₀ = 4`, `γ = 1`, the edge equation reads `Ĩ' = Ĩ`: `3 eᵗ` solves it. -/
example : IsEdgeSolution 1 4 (fun _ => 2) (fun t => 3 * exp t) 1 := by
  refine ⟨(by fun_prop : Continuous fun s : ℝ => 1 * (4 / 2 - 1) * (3 * exp s)).intervalIntegrable
    0 1, fun t _ => ?_⟩
  norm_num [intervalIntegral.integral_const_mul, integral_exp]
  ring

/-- The constant path `3` is not a solution with `ρ ≡ 2`, `R₀ = 4`: it would need
`3 = 3 + ∫₀¹ 3`. -/
example : ¬ IsEdgeSolution 1 4 (fun _ => 2) (fun _ => 3) 1 := by
  intro h
  have := h.eq_add_integral 1 ⟨zero_le_one, le_rfl⟩
  norm_num at this

/-! ### Delayed feedback on new infections -/

/-- `max 1 (2 · 6 / 4) = 3` past the threshold and `max 1 (2 · 1 / 4) = 1` short of it. -/
example : delayedRestriction 2 4 6 = 3 ∧ delayedRestriction 2 4 1 = 1 := by
  constructor <;> norm_num [delayedRestriction]

/-- `Ĩ⋆ = R₀ λ_C / σ = 2 · 3 / 1 = 6`, not `R₀ σ / λ_C`. -/
example : feedbackEquilibrium 2 1 3 = 6 ∧ feedbackEquilibrium 2 1 3 ≠ 2 * 1 / 3 := by
  norm_num [feedbackEquilibrium]

/-- The feedback field vanishes at the equilibrium delayed value `6`, grows short of the
threshold (`v = 1`) and decays past the equilibrium (`v = 12`). -/
example : feedbackField 1 2 1 3 4 6 = 0 ∧ feedbackField 1 2 1 3 4 1 = 4 ∧
    feedbackField 1 2 1 3 4 12 = -2 := by
  norm_num [feedbackField, delayedRestriction]

/-- The equilibrium `6` is a constant solution (`γ = 1`, `R₀ = 2`, `σ = 1`, `λ_C = 3`, `d = 1`). -/
example : IsDelayedFeedbackSolution 1 2 1 3 1 (fun _ => 6) (fun _ => 6) := by
  refine ⟨fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩
  convert hasDerivWithinAt_const t (Ici t) (6 : ℝ) using 1
  norm_num [delayedRestriction]

/-- The constant `3` is not a solution: the field is `(2 / 1 - 1) · 3 = 3 ≠ 0`. -/
example : ¬ IsDelayedFeedbackSolution 1 2 1 3 1 (fun _ => 3) (fun _ => 3) := by
  intro h
  have h0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.hasDerivWithinAt 0 le_rfl)
    (hasDerivWithinAt_const 0 _ (3 : ℝ))
  norm_num [delayedRestriction] at h0

/-- Below the threshold the restriction is `1`: with `R₀ = 1 / 2`, `γ = 1`, `σ = 1`, `λ_C = 3`,
`d = 1` and constant history `1`, the path `exp (-(max t 0) / 2)` solves `Ĩ' = -Ĩ / 2`. -/
example : IsDelayedFeedbackSolution 1 (1 / 2) 1 3 1 (fun _ => 1)
    (fun t => exp (-(max t 0) / 2)) := by
  refine ⟨fun s hs => ?_, by fun_prop, fun t ht => ?_⟩
  · simp [max_eq_right hs.2]
  · have hle : exp (-(max (t - 1) 0) / 2) ≤ 1 := by
      rw [exp_le_one_iff]
      have := le_max_right (t - 1) 0
      linarith
    have hres : delayedRestriction 1 3 (exp (-(max (t - 1) 0) / 2)) = 1 := by
      rw [delayedRestriction, max_eq_left]
      linarith
    have hd : HasDerivAt (fun s => exp (-s / 2)) (exp (-t / 2) * (-1 / 2)) t := by
      have := ((hasDerivAt_id' t).neg.div_const 2).exp
      simpa [neg_div] using this
    refine (hd.hasDerivWithinAt.congr (fun s hs => ?_) ?_).congr_deriv ?_
    · simp [max_eq_left (le_trans ht hs)]
    · simp [max_eq_left ht]
    · rw [hres, max_eq_left ht]
      ring

/-- The delay matters: `Ĩ(s) = 6 + 3 min s 0` (history on `[-1, 0]`, constant `6` afterwards)
solves the equation with the current value in place of the delayed one, but not the delayed
equation, since at `t = 0` the delayed value `Ĩ(-1) = 3` gives the field `6 ≠ 0`. -/
example : (∀ t, 0 ≤ t → feedbackField 1 2 1 3 (6 + 3 * min t 0) (6 + 3 * min t 0) = 0) ∧
    ¬ IsDelayedFeedbackSolution 1 2 1 3 1 (fun s => 6 + 3 * min s 0)
      (fun s => 6 + 3 * min s 0) := by
  refine ⟨fun t ht => ?_, fun h => ?_⟩
  · rw [min_eq_right ht]
    norm_num [feedbackField, delayedRestriction]
  · have hc : HasDerivWithinAt (fun s : ℝ => 6 + 3 * min s 0) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (6 : ℝ)).congr (fun s hs => by
        rw [min_eq_right (mem_Ici.1 hs)]; ring) (by norm_num)
    have h0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.hasDerivWithinAt 0 le_rfl) hc
    norm_num [delayedRestriction] at h0

/-! ### Distributed feedback delay -/

/-- The exponential density `2 e^{-2 τ}` has total mass `𝔉(0) = 1`. -/
example : expDelayTransform 2 0 = 1 := by
  have hfun : ∀ τ : ℝ, ((2 : ℝ) : ℂ) * Complex.exp (-((2 : ℝ) * τ)) * Complex.exp (-(0 * τ)) =
      2 * Complex.exp ((-2 : ℂ) * τ) := fun τ => by
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one]
    push_cast; ring_nf
  rw [expDelayTransform]
  simp_rw [hfun]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by norm_num)]
  norm_num

/-- `𝔉(1) = 2 / 3` for the exponential density with `δ = 2`. -/
example : expDelayTransform 2 1 = 2 / 3 := by
  rw [expDelayTransform_eq (by norm_num)]
  norm_num

/-- Unfolding the shifted transform: with `δ = 2` and `d = 1`,
`𝔉(0) = 2 e² ∫_{τ > 1} e^{-2 τ} dτ = 1`. -/
example : shiftedExpDelayTransform 2 1 0 = 1 := by
  have hfun : ∀ τ : ℝ, ((2 : ℝ) : ℂ) * Complex.exp (-((2 : ℝ) * (τ - (1 : ℝ)))) *
      Complex.exp (-(0 * τ)) = (2 * Complex.exp 2) * Complex.exp ((-2 : ℂ) * τ) := fun τ => by
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one]
    rw [mul_assoc, ← Complex.exp_add]
    push_cast; ring_nf
  rw [shiftedExpDelayTransform]
  simp_rw [hfun]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by norm_num)]
  have he : Complex.exp 2 * Complex.exp (-2 * ((1 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; push_cast; norm_num
  linear_combination he

/-- The shifted density with `δ = 2`, `d = 1` has total mass `1` and `𝔉(1) = 2 e^{-1} / 3`. -/
example : shiftedExpDelayTransform 2 1 0 = 1 ∧
    shiftedExpDelayTransform 2 1 1 = 2 * Complex.exp (-1) / 3 := by
  constructor
  · rw [shiftedExpDelayTransform_eq (by norm_num)]
    norm_num
  · rw [shiftedExpDelayTransform_eq (by norm_num)]
    norm_num

/-! ### Feedback on hospital and ICU occupancy -/

/-- `ρ_H x = 1 + x`, `ρ_T x = 1 + 2 x`, `H_max = 4`, `T_max = 3`, `ρ_max = 5`: hospital-driven
`4`, ICU-driven `3`, and the cap `5` when either occupancy exceeds its threshold. -/
example : hospitalRestriction (fun x => 1 + x) (fun x => 1 + 2 * x) 4 3 5 3 (1 / 2) = 4 ∧
    hospitalRestriction (fun x => 1 + x) (fun x => 1 + 2 * x) 4 3 5 (1 / 2) 1 = 3 ∧
    hospitalRestriction (fun x => 1 + x) (fun x => 1 + 2 * x) 4 3 5 5 1 = 5 ∧
    hospitalRestriction (fun x => 1 + x) (fun x => 1 + 2 * x) 4 3 5 1 4 = 5 := by
  norm_num [hospitalRestriction]

/-- The infection field at `σ = 3`, `γ = 2`, `ρ = 2`, `I = (5, 1)`:
`(3 / 2) · 16 · rᵢ fᵢ / 5 - 2 Iᵢ` is `-38 / 5` and `98 / 5`. -/
example : infectionField 3 2 ![(1 / 4 : ℝ), 3 / 4] ![2, 6] 2 ![5, 1] 0 = -38 / 5 ∧
    infectionField 3 2 ![(1 / 4 : ℝ), 3 / 4] ![2, 6] 2 ![5, 1] 1 = 98 / 5 := by
  norm_num [infectionField, weightedInfected, meanActivity, Fin.sum_univ_two]

/-- The hospital field `γ pᵢ Iᵢ - φ Hᵢ` at `γ = 2`, `φ = 3`. -/
example : hospitalField 2 3 ![(1 / 2 : ℝ), 1 / 4] ![5, 1] ![1, 2] 0 = 2 ∧
    hospitalField 2 3 ![(1 / 2 : ℝ), 1 / 4] ![5, 1] ![1, 2] 1 = -11 / 2 := by
  norm_num [hospitalField]

/-- The ICU field `φ pᵢ Hᵢ - τ Tᵢ` at `φ = 3`, `τ = 5`. -/
example : icuField 3 5 ![(1 / 3 : ℝ), 1 / 2] ![1, 2] ![1, 1] 0 = -4 ∧
    icuField 3 5 ![(1 / 3 : ℝ), 1 / 2] ![1, 2] ![1, 1] 1 = -2 := by
  norm_num [icuField]

/-- **An explicit equilibrium of the hospital-controlled model.** With `σ = 4`, `γ = 2`,
`φ = τ = 1`, `f = (1/2, 1/2)`, `r = (1, 3)` (so `R₀ = 5`), `p^{IH} = (1/2, 1/3)`,
`p^{HT} = (1/2, 1/2)`, `ρ_H x = 1 + 8 x / 3`, `ρ_T x = 1 + x`, `H_max = T_max = 3` and
`ρ_max = 9`, the states `I = (1/2, 3/2)` (`Ĩ = 5`), `H = (1/2, 1)` and `T = (1/4, 1/2)` form an
equilibrium.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, Proposition 3 and its
proof. -/
theorem hospital_equilibrium :
    IsHospitalEquilibrium 4 2 1 1 ![(1 / 2 : ℝ), 1 / 2] ![1, 3] ![1 / 2, 1 / 3] ![1 / 2, 1 / 2]
      (fun x => 1 + 8 * x / 3) (fun x => 1 + x) 3 3 9 ![1 / 2, 3 / 2] ![1 / 2, 1]
      ![1 / 4, 1 / 2] := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    norm_num [infectionField, hospitalField, icuField, hospitalRestriction, weightedInfected,
      meanActivity, Fin.sum_univ_two]

/-- At this equilibrium the restriction equals `R₀ = 5`. -/
example : basicReproductionNumber 4 2 ![(1 / 2 : ℝ), 1 / 2] ![1, 3] = 5 ∧
    hospitalRestriction (fun x => 1 + 8 * x / 3) (fun x => 1 + x) 3 3 9 (1 / 2 + 1)
      (1 / 4 + 1 / 2) = 5 := by
  norm_num [basicReproductionNumber, secondActivityMoment, meanActivity, Fin.sum_univ_two,
    hospitalRestriction]

/-- With the steeper hospital controller `ρ_H x = 1 + 2 x` the same states are not an
equilibrium: the restriction is `4 ≠ R₀`. -/
example : ¬ IsHospitalEquilibrium 4 2 1 1 ![(1 / 2 : ℝ), 1 / 2] ![1, 3] ![1 / 2, 1 / 3]
    ![1 / 2, 1 / 2] (fun x => 1 + 2 * x) (fun x => 1 + x) 3 3 9 ![1 / 2, 3 / 2] ![1 / 2, 1]
    ![1 / 4, 1 / 2] := by
  intro h
  have := h.infection 0
  norm_num [infectionField, hospitalRestriction, weightedInfected, meanActivity,
    Fin.sum_univ_two] at this

/-- The equilibrium states, held constant, solve the hospital-controlled model. -/
example : IsHospitalSolution 4 2 1 1 ![(1 / 2 : ℝ), 1 / 2] ![1, 3] ![1 / 2, 1 / 3]
    ![1 / 2, 1 / 2] (fun x => 1 + 8 * x / 3) (fun x => 1 + x) 3 3 9 (fun _ => ![1 / 2, 3 / 2])
    (fun _ => ![1 / 2, 1]) (fun _ => ![1 / 4, 1 / 2]) := by
  refine ⟨fun _ => ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩,
    fun t _ i => ?_, fun t _ i => ?_, fun t _ i => ?_⟩
  · rw [hospital_equilibrium.infection i]; exact hasDerivWithinAt_const _ _ _
  · rw [hospital_equilibrium.hospital i]; exact hasDerivWithinAt_const _ _ _
  · rw [hospital_equilibrium.icu i]; exact hasDerivWithinAt_const _ _ _

/-- The same states held constant are not a solution under the controller `1 + 2 x`. -/
example : ¬ IsHospitalSolution 4 2 1 1 ![(1 / 2 : ℝ), 1 / 2] ![1, 3] ![1 / 2, 1 / 3]
    ![1 / 2, 1 / 2] (fun x => 1 + 2 * x) (fun x => 1 + x) 3 3 9 (fun _ => ![1 / 2, 3 / 2])
    (fun _ => ![1 / 2, 1]) (fun _ => ![1 / 4, 1 / 2]) := by
  intro h
  have h0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.infection 0 le_rfl 0)
    (hasDerivWithinAt_const 0 _ _)
  norm_num [infectionField, hospitalRestriction, weightedInfected, meanActivity,
    Fin.sum_univ_two] at h0

/-- Proposition 3 on the explicit equilibrium: the hospital total is
`(γ / φ) Ĩ E[r p^{IH}] / E[r²] = 2 · 5 · (3 / 4) / 5 = 3 / 2`. -/
example : (∑ i, (![1 / 2, 1] : Fin 2 → ℝ) i) = 3 / 2 ∧
    2 / 1 * weightedInfected ![(1 : ℝ), 3] ![1 / 2, 3 / 2] *
      (∑ i, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i * (![(1 : ℝ), 3] : Fin 2 → ℝ) i *
        (![(1 / 2 : ℝ), 1 / 3] : Fin 2 → ℝ) i) /
      secondActivityMoment ![(1 / 2 : ℝ), 1 / 2] ![1, 3] = 3 / 2 := by
  norm_num [weightedInfected, secondActivityMoment, Fin.sum_univ_two]

/-! ### Time-varying solutions of the hospital-controlled model -/

/-- **A time-varying solution of the hospital-controlled model.** With one type (`f = r = 1`),
`σ = 2`, `γ = φ = 1`, `τ = 2`, `p^{IH} = p^{HT} = 0`, `ρ_H x = 2 / (1 + x)`, `ρ_T ≡ 0` and
thresholds `10`, the occupancies `H = e^{-t}` and `T = e^{-2 t}` decay on their own, the
restriction is `2 / (1 + e^{-t})`, and `I = exp (1 - e^{-t})` grows at the rate
`R₀ / ρ - 1 = e^{-t}`. -/
theorem isHospitalSolution_decay :
    IsHospitalSolution 2 1 1 2 ![(1 : ℝ)] ![1] ![0] ![0] (fun x => 2 / (1 + x)) (fun _ => 0)
      10 10 5 (fun t => ![exp (1 - exp (-t))]) (fun t => ![exp (-t)])
      (fun t => ![exp (-2 * t)]) := by
  refine ⟨fun i => ?_, fun t ht i => ?_, fun t ht i => ?_, fun t ht i => ?_⟩ <;> fin_cases i
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] <;>
      fun_prop
  · have h1 : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h2 : exp (-2 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hpos : 0 < 1 + exp (-t) := by positivity
    have hres : hospitalRestriction (fun x => 2 / (1 + x)) (fun _ => (0 : ℝ)) 10 10 5
        (∑ j, (![exp (-t)] : Fin 1 → ℝ) j) (∑ j, (![exp (-2 * t)] : Fin 1 → ℝ) j) =
        2 / (1 + exp (-t)) := by
      simp only [hospitalRestriction, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]
      split_ifs with h
      · rcases h with h | h <;> linarith
      · exact max_eq_left (by positivity)
    have hd : HasDerivAt (fun s => exp (1 - exp (-s))) (exp (1 - exp (-t)) * exp (-t)) t := by
      have := (((hasDerivAt_neg t).exp).const_sub 1).exp
      convert this using 1
      ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [infectionField, hres]
    convert hd.hasDerivWithinAt using 1
    simp only [weightedInfected, meanActivity, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    field_simp
    ring
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hospitalField]
    convert ((hasDerivAt_neg t).exp).hasDerivWithinAt using 1
    ring
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, icuField]
    convert (((hasDerivAt_id' t).const_mul (-2)).exp).hasDerivWithinAt using 1
    ring

/-- Only the hospital equation fails: with no infection (`I ≡ 0`), no ICU occupancy and a
constant hospital occupancy `1`, the infection and ICU equations hold but `H' = -φ H` does not. -/
example : ¬ IsHospitalSolution 2 1 1 2 ![(1 : ℝ)] ![1] ![0] ![0] (fun x => 2 / (1 + x))
    (fun _ => 0) 10 10 5 (fun _ => ![0]) (fun _ => ![1]) (fun _ => ![0]) := by
  intro h
  have h0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.hospital 0 le_rfl 0)
    (hasDerivWithinAt_const 0 _ _)
  norm_num [hospitalField] at h0

/-- Only the ICU equation fails: with `I ≡ 0`, `H ≡ 0` and a constant ICU occupancy `1`, the
infection and hospital equations hold but `T' = -τ T` does not. -/
example : ¬ IsHospitalSolution 2 1 1 2 ![(1 : ℝ)] ![1] ![0] ![0] (fun x => 2 / (1 + x))
    (fun _ => 0) 10 10 5 (fun _ => ![0]) (fun _ => ![0]) (fun _ => ![1]) := by
  intro h
  have h0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.icu 0 le_rfl 0)
    (hasDerivWithinAt_const 0 _ _)
  norm_num [icuField] at h0

/-- Only continuity fails: with `I ≡ 0`, `T ≡ 0` and the hospital occupancy `e^{-t}` before
`t = 1` and `2 e^{-t}` from `t = 1` on, every right derivative matches `H' = -φ H`, but the
occupancy jumps at `t = 1`. -/
example : ¬ IsHospitalSolution 2 1 1 2 ![(1 : ℝ)] ![1] ![0] ![0] (fun x => 2 / (1 + x))
    (fun _ => 0) 10 10 5 (fun _ => ![0]) (fun t => ![(if t < 1 then 1 else 2) * exp (-t)])
    (fun _ => ![0]) := by
  intro h
  have hc : ContinuousWithinAt (fun s : ℝ => (if s < 1 then (1 : ℝ) else 2) * exp (-s))
      (Ioo 0 1) 1 := by
    have := ((h.continuousOn 0).2.1 1 (by norm_num : (1 : ℝ) ∈ Ici 0)).mono
      (show Ioo (0 : ℝ) 1 ⊆ Ici 0 from fun x hx => hx.1.le)
    simpa only [Fin.isValue, Matrix.cons_val_zero] using this
  have h1 := hc.tendsto
  have h2 : Tendsto (fun s : ℝ => (if s < 1 then (1 : ℝ) else 2) * exp (-s)) (𝓝[Ioo 0 1] 1)
      (𝓝 (exp (-1))) := by
    have : Tendsto (fun s : ℝ => exp (-s)) (𝓝[Ioo 0 1] 1) (𝓝 (exp (-1))) :=
      ((continuous_exp.comp continuous_neg).tendsto 1).mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [hs.2]
  have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
  have h3 := tendsto_nhds_unique h1 h2
  norm_num at h3

/-! ### Advisory: isolating negatives and transforms away from `z = 0` -/

/-- Only the hospital balance fails: with no infection, hospital occupancy `(1, 0)` and the ICU
occupancy `(1/2, 0)` that balances it, the infection and ICU balances hold but the hospital
balance does not. -/
example : ¬ IsHospitalEquilibrium 4 2 1 1 ![(1 / 2 : ℝ), 1 / 2] ![1, 3] ![1 / 2, 1 / 3]
    ![1 / 2, 1 / 2] (fun x => 1 + 8 * x / 3) (fun x => 1 + x) 3 3 9 ![0, 0] ![1, 0]
    ![1 / 2, 0] := by
  intro h
  have := h.hospital 0
  norm_num [hospitalField] at this

/-- Only the ICU balance fails: with no infection, no hospital occupancy and ICU occupancy
`(1, 0)`, the infection and hospital balances hold but the ICU balance does not. -/
example : ¬ IsHospitalEquilibrium 4 2 1 1 ![(1 / 2 : ℝ), 1 / 2] ![1, 3] ![1 / 2, 1 / 3]
    ![1 / 2, 1 / 2] (fun x => 1 + 8 * x / 3) (fun x => 1 + x) 3 3 9 ![0, 0] ![0, 0]
    ![1, 0] := by
  intro h
  have := h.icu 0
  norm_num [icuField] at this

/-- Unfolding the exponential transform away from `z = 0`: with `δ = 2`,
`𝔉(1) = 2 ∫_{τ > 0} e^{-3 τ} dτ = 2 / 3`. -/
example : expDelayTransform 2 1 = 2 / 3 := by
  have hfun : ∀ τ : ℝ, ((2 : ℝ) : ℂ) * Complex.exp (-((2 : ℝ) * τ)) * Complex.exp (-(1 * τ)) =
      2 * Complex.exp ((-3 : ℂ) * τ) := fun τ => by
    rw [mul_assoc, ← Complex.exp_add]
    push_cast; ring_nf
  rw [expDelayTransform]
  simp_rw [hfun]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by norm_num)]
  norm_num

/-- Unfolding the shifted transform away from `z = 0`: with `δ = 2` and `d = 1`,
`𝔉(1) = 2 e² ∫_{τ > 1} e^{-3 τ} dτ = 2 e^{-1} / 3`. -/
example : shiftedExpDelayTransform 2 1 1 = 2 * Complex.exp (-1) / 3 := by
  have hfun : ∀ τ : ℝ, ((2 : ℝ) : ℂ) * Complex.exp (-((2 : ℝ) * (τ - (1 : ℝ)))) *
      Complex.exp (-(1 * τ)) = (2 * Complex.exp 2) * Complex.exp ((-3 : ℂ) * τ) := fun τ => by
    rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    push_cast; ring_nf
  rw [shiftedExpDelayTransform]
  simp_rw [hfun]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by norm_num)]
  have he : Complex.exp 2 * Complex.exp (-3 * ((1 : ℝ) : ℂ)) = Complex.exp (-1) := by
    rw [← Complex.exp_add]; push_cast; norm_num
  linear_combination (2 / 3 : ℂ) * he

end DomainsTest.Biology.Epidemiology.InfectionRateFeedback
