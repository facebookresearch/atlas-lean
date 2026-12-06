/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SociallyStructuredFeedbackSIR
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count

/-! Tests for the socially structured feedback SIR model, on two features with the counting
measure `μ₂` and on one feature with a Dirac measure.

* Values of every definition at asymmetric data: `totalInfected`, both Euler steps at both
  features, the infected total after one step (also through `eulerTotalInfected_eq`), the
  short-horizon cost with `ψ(x) = x²`, the control of one step, the feedback control at `t = 2`
  and the homogeneous-mixing field.
* Solutions of the controlled model: no susceptibles (exponential decay of the infected), the
  logistic pair on one feature, and constant states whose controlled force of infection vanishes;
  three non-solutions, each failing exactly one of the three equations.
* The feedback-controlled model: a constant solution with vanishing effective kernel, a
  non-solution, and the admissibility theorem applied at the equality `δ κ = s₀ ī ψ'(Ī)`.
* Homogeneous mixing: two solutions, two non-solutions each failing exactly one equation, the
  one-feature equivalence, the equilibrium criterion and the impossibility of a constant nonzero
  infected fraction. -/

@[expose] public section

open MeasureTheory Real Set Filter

namespace DomainsTest.Biology.Epidemiology.SociallyStructuredFeedbackSIR

open Domains.Biology.Epidemiology.SociallyStructuredFeedbackSIR

/-- The counting measure on two features. -/
noncomputable abbrev μ₂ : Measure (Fin 2) := Measure.count

theorem integral_two (f : Fin 2 → ℝ) : ∫ x, f x ∂μ₂ = f 0 + f 1 := by
  simp [μ₂, integral_count, Fin.sum_univ_two]

theorem integral_prod_two (f : Fin 2 × Fin 2 → ℝ) :
    ∫ p, f p ∂μ₂.prod μ₂ = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [integral_prod _ Integrable.of_finite]
  simp [μ₂, integral_count, Fin.sum_univ_two]
  ring

theorem deriv_sq (x : ℝ) : deriv (fun x : ℝ => x ^ 2) x = 2 * x := by
  simp

theorem integral_unit (f : Unit → ℝ) : ∫ x, f x ∂Measure.dirac () = f () := integral_dirac f ()

/-! ### Definitions on two features -/

/-- Susceptible densities `(2, 3)`. -/
noncomputable abbrev s₂ : Fin 2 → ℝ := ![2, 3]
/-- Infected densities `(5, 7)`. -/
noncomputable abbrev i₂ : Fin 2 → ℝ := ![5, 7]
/-- Recovery rates `(4, 6)`. -/
noncomputable abbrev γ₂ : Fin 2 → ℝ := ![4, 6]
/-- An asymmetric interaction kernel. -/
noncomputable abbrev β₂ : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![7, 11]]
/-- An asymmetric control; `β₂ - u₂ = ((1, 1), (4, 6))`. -/
noncomputable abbrev u₂ : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 5]]

/-- `I(2) = (5 + 7) · 3` for `i(a, t) = i₂(a) (t + 1)`. -/
example : totalInfected μ₂ (fun a t => i₂ a * (t + 1)) 2 = 36 := by
  simp [totalInfected]; norm_num

/-- Euler step of the susceptibles: `2 - (1/2) · 2 · 12 = -10` and `3 - (1/2) · 3 · 62 = -90`. -/
example : eulerSusceptible μ₂ (1 / 2) β₂ u₂ s₂ i₂ 0 = -10 ∧
    eulerSusceptible μ₂ (1 / 2) β₂ u₂ s₂ i₂ 1 = -90 := by
  simp [eulerSusceptible]; norm_num

/-- Euler step of the infected: `5 + 12 - 10 = 7` and `7 + 93 - 21 = 79`. -/
example : eulerInfected μ₂ (1 / 2) β₂ u₂ γ₂ s₂ i₂ 0 = 7 ∧
    eulerInfected μ₂ (1 / 2) β₂ u₂ γ₂ s₂ i₂ 1 = 79 := by
  simp [eulerInfected]; norm_num

/-- The infected total after one step is `7 + 79 = 86`. -/
theorem eulerTotalInfected_two : eulerTotalInfected μ₂ (1 / 2) β₂ u₂ γ₂ s₂ i₂ = 86 := by
  simp [eulerTotalInfected, eulerInfected]; norm_num

/-- The expansion of `I(t + h)` agrees: `12 + (1/2) (2 · 12 - 20 + 3 · 62 - 42) = 86`. -/
example : eulerTotalInfected μ₂ (1 / 2) β₂ u₂ γ₂ s₂ i₂ = 86 := by
  rw [eulerTotalInfected_eq (1 / 2) (measurable_of_finite _) (measurable_of_finite _)
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    ⟨3, fun a => by fin_cases a <;> norm_num⟩ ⟨7, fun a => by fin_cases a <;> norm_num⟩
    ⟨6, fun a => by fin_cases a <;> norm_num⟩
    ⟨11, fun a b => by fin_cases a <;> fin_cases b <;> norm_num⟩
    ⟨5, fun a b => by fin_cases a <;> fin_cases b <;> norm_num⟩]
  simp; norm_num

/-- A penalty weight. -/
noncomputable abbrev ν₂ : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 4]]

/-- The short-horizon cost with `ψ(x) = x²`: `86² + (1/2)(1 + 8 + 27 + 100) = 7464`. -/
example : shortHorizonCost μ₂ (fun x => x ^ 2) ν₂ (1 / 2) β₂ γ₂ s₂ i₂ u₂ = 7464 := by
  rw [shortHorizonCost, eulerTotalInfected_two, integral_prod_two]
  norm_num

/-- A penalty `κ`. -/
noncomputable abbrev κ₂ : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![5, 7]]

/-- The control of one step at slope `11`: `u(0, 1) = 2 · 7 · 11 / 3` and
`u(1, 0) = 3 · 5 · 11 / 5`. -/
example : stepControl κ₂ s₂ i₂ 11 0 1 = 154 / 3 ∧ stepControl κ₂ s₂ i₂ 11 1 0 = 33 := by
  simp [stepControl]; norm_num

/-- The feedback control at `t = 2` for `s(a, t) = s₂(a) + t`, `i(a, t) = i₂(a) t`,
`κ(a, a_*, t) = κ₂(a, a_*) + t` and `ψ(x) = x²`: `I(2) = 24` and
`u(0, 1, 2) = 4 · 14 · 48 / 5`. -/
example : feedbackControl μ₂ (fun x => x ^ 2) (fun a b t => κ₂ a b + t) (fun a t => s₂ a + t)
    (fun a t => i₂ a * t) 0 1 2 = 2688 / 5 := by
  simp only [feedbackControl, totalInfected, integral_two, deriv_sq]
  norm_num

/-- The homogeneous-mixing field with `ψ(x) = x²`, `β = 13`, `γ = 5`, `κ = 4` at `(S, I) = (2, 3)`:
the effective rate is `13 - 2 · 3 · 6 / 4 = 4`, so the field is `(-24, 24 - 15)`. -/
theorem homogeneousField_two_three : homogeneousField 13 5 4 (fun x => x ^ 2) 2 3 = (-24, 9) := by
  simp only [homogeneousField, deriv_sq]
  norm_num

/-- With `γ = 5 ≠ 0` and `I = 3 ≠ 0`, `(2, 3)` is not an equilibrium. -/
example : homogeneousField 13 5 4 (fun x => x ^ 2) 2 3 ≠ 0 :=
  fun h => absurd ((homogeneousField_eq_zero_iff (by norm_num) 2 3).1 h) (by norm_num)

/-! ### Solutions of the controlled model -/

/-- Without susceptibles, the infected decay as `i(a, t) = i₂(a) e^{-γ₂(a) t}` and the recovered
are `r(a, t) = i₂(a) (1 - e^{-γ₂(a) t})`, for any kernel and control. -/
theorem isSolution_noSusceptibles :
    IsSolution μ₂ β₂ γ₂ (fun a b _ => u₂ a b) (fun _ _ => 0)
      (fun a t => i₂ a * exp (-γ₂ a * t)) (fun a t => i₂ a * (1 - exp (-γ₂ a * t))) := by
  refine ⟨fun a t _ => ?_, fun a t _ => ?_, fun a t _ => ?_⟩
  · simpa using hasDerivAt_const t (0 : ℝ)
  · have := (((hasDerivAt_id' t).const_mul (-γ₂ a)).exp).const_mul (i₂ a)
    convert this using 1
    ring
  · have := ((((hasDerivAt_id' t).const_mul (-γ₂ a)).exp).const_sub 1).const_mul (i₂ a)
    convert this using 1
    ring

/-- The logistic curve `s(t) = 1 / (1 + e^t)` solves `s' = s (s - 1)`. -/
theorem hasDerivAt_logistic (t : ℝ) :
    HasDerivAt (fun x => (1 + exp x)⁻¹) ((1 + exp t)⁻¹ * ((1 + exp t)⁻¹ - 1)) t := by
  have hne : 1 + exp t ≠ 0 := by positivity
  have := ((hasDerivAt_exp t).const_add 1).fun_inv hne
  convert this using 1
  field_simp
  ring

/-- One feature with `β - u = 1` and `γ = 0`: the logistic pair `s(t) = 1 / (1 + e^t)`,
`i(t) = 1 - s(t)` solves the model, with `s` decreasing. -/
theorem isSolution_logistic :
    IsSolution (Measure.dirac ()) (fun _ _ => 3) (fun _ => 0) (fun _ _ _ => 2)
      (fun _ t => (1 + exp t)⁻¹) (fun _ t => 1 - (1 + exp t)⁻¹) (fun _ _ => 1) := by
  refine ⟨fun a t _ => ?_, fun a t _ => ?_, fun a t _ => ?_⟩
  · simp only [integral_unit]
    convert hasDerivAt_logistic t using 1
    ring
  · simp only [integral_unit]
    convert (hasDerivAt_logistic t).const_sub 1 using 1
    ring
  · simpa using hasDerivAt_const t (1 : ℝ)

/-- A kernel with `(β - u)(a, ·)` orthogonal to `(2, 1)` for both features:
`β - u = ((1, -2), (3, -6))`. -/
noncomputable abbrev βb : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![5, 2]]
/-- The control paired with `βb`. -/
noncomputable abbrev ub : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![2, 8]]

/-- With `γ = 0` and infected densities `(2, 1)`, every constant state solves the model: the
controlled force of infection vanishes at both features. -/
theorem isSolution_balanced :
    IsSolution μ₂ βb (fun _ => 0) (fun a b _ => ub a b) (fun a _ => s₂ a) (fun a _ => ![2, 1] a)
      (fun a _ => γ₂ a) := by
  refine ⟨fun a t _ => ?_, fun a t _ => ?_, fun a t _ => ?_⟩
  · exact (hasDerivAt_const t (s₂ a)).congr_deriv (by fin_cases a <;> norm_num [Fin.sum_univ_two])
  · exact (hasDerivAt_const t (![2, 1] a)).congr_deriv
      (by fin_cases a <;> norm_num [Fin.sum_univ_two])
  · exact (hasDerivAt_const t (γ₂ a)).congr_deriv (by simp)

/-- Not a solution because of the susceptible equation alone: one feature with `β - u = 3`,
`s = 2`, `i = 5`, `γ = 6` and `r(t) = 30 t` satisfies the infected and recovered equations, but
`s` is constant while `-s (β - u) i = -30`. -/
example : ¬ IsSolution (Measure.dirac ()) (fun _ _ => 4) (fun _ => 6) (fun _ _ _ => 1)
    (fun _ _ => 2) (fun _ _ => 5) (fun _ t => 30 * t) := by
  intro h
  have hs := (h.hasDerivAt_s () 0 le_rfl).unique (hasDerivAt_const 0 (2 : ℝ))
  simp only [integral_unit] at hs
  norm_num at hs

/-- The infected and recovered equations hold for the previous data. -/
example : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun _ : ℝ => (5 : ℝ)) (2 * ∫ _b, (4 - 1) * (5 : ℝ) ∂Measure.dirac () - 6 * 5) t ∧
      HasDerivAt (fun t : ℝ => 30 * t) (6 * 5) t := by
  intro t _
  refine ⟨?_, ?_⟩
  · simp only [integral_unit]; norm_num; exact hasDerivAt_const t (5 : ℝ)
  · convert (hasDerivAt_id' t).const_mul (30 : ℝ) using 1; norm_num

/-- Not a solution because of the infected equation alone: no susceptibles, `i = 5` constant,
`γ = 2` and `r(t) = 10 t`. -/
example : ¬ IsSolution (Measure.dirac ()) (fun _ _ => 4) (fun _ => 2) (fun _ _ _ => 1)
    (fun _ _ => 0) (fun _ _ => 5) (fun _ t => 10 * t) := by
  intro h
  have hi := (h.hasDerivAt_i () 0 le_rfl).unique (hasDerivAt_const 0 (5 : ℝ))
  simp only [integral_unit] at hi
  norm_num at hi

/-- The susceptible and recovered equations hold for the previous data. -/
example : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(0 * ∫ _b, (4 - 1) * (5 : ℝ) ∂Measure.dirac ())) t ∧
      HasDerivAt (fun t : ℝ => 10 * t) (2 * 5) t := by
  intro t _
  refine ⟨by simpa using hasDerivAt_const t (0 : ℝ), ?_⟩
  convert (hasDerivAt_id' t).const_mul (10 : ℝ) using 1; norm_num

/-- Not a solution because of the recovered equation alone: no susceptibles,
`i(t) = 5 e^{-2 t}`, `γ = 2` and `r = 0`. -/
example : ¬ IsSolution (Measure.dirac ()) (fun _ _ => 4) (fun _ => 2) (fun _ _ _ => 1)
    (fun _ _ => 0) (fun _ t => 5 * exp (-2 * t)) (fun _ _ => 0) := by
  intro h
  have hr := (h.hasDerivAt_r () 0 le_rfl).unique (hasDerivAt_const 0 (0 : ℝ))
  norm_num at hr

/-- The susceptible and infected equations hold for the previous data. -/
example : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (-(0 * ∫ _b, (4 - 1) * (5 * exp (-2 * t)) ∂Measure.dirac ())) t ∧
      HasDerivAt (fun t : ℝ => 5 * exp (-2 * t))
        (0 * (∫ _b, (4 - 1) * (5 * exp (-2 * t)) ∂Measure.dirac ()) -
          2 * (5 * exp (-2 * t))) t := by
  intro t _
  refine ⟨by simpa using hasDerivAt_const t (0 : ℝ), ?_⟩
  convert (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).const_mul (5 : ℝ) using 1
  ring

/-! ### The feedback-controlled model -/

/-- One feature with `ψ(x) = x²`, `κ = 2`, `γ = 0` and `β = 18 = s i ψ'(i) / κ` at `s = 2`,
`i = 3`: the constant state solves the feedback-controlled model, since its effective kernel
vanishes. -/
theorem isFeedbackSolution_balanced :
    IsFeedbackSolution (Measure.dirac ()) (fun _ _ => 18) (fun _ => 0) (fun _ _ _ => 2)
      (fun x => x ^ 2) (fun _ _ => 2) (fun _ _ => 3) (fun _ _ => 1) := by
  refine ⟨fun a t _ => ?_, fun a t _ => ?_, fun a t _ => ?_⟩
  · simp only [feedbackControl, totalInfected, integral_unit, deriv_sq]
    norm_num
    exact hasDerivAt_const t _
  · simp only [feedbackControl, totalInfected, integral_unit, deriv_sq]
    norm_num
    exact hasDerivAt_const t _
  · simpa using hasDerivAt_const t (1 : ℝ)

/-- The same state is not a solution for `β = 19`: the effective kernel is then `1`. -/
example : ¬ IsFeedbackSolution (Measure.dirac ()) (fun _ _ => 19) (fun _ => 0) (fun _ _ _ => 2)
    (fun x => x ^ 2) (fun _ _ => 2) (fun _ _ => 3) (fun _ _ => 1) := by
  intro h
  have h' : IsSolution _ _ _ _ _ _ _ := h
  have hs := (h'.hasDerivAt_s () 0 le_rfl).unique (hasDerivAt_const 0 (2 : ℝ))
  simp only [feedbackControl, totalInfected, integral_unit, deriv_sq] at hs
  norm_num at hs

/-- The balanced feedback solution meets the hypotheses of the admissibility theorem with
equality `δ κ = s₀ ī ψ'(Ī) = 36` (`δ = 18`, `ī = Ī = 3`), so its effective kernel is
nonnegative. -/
example : ∀ (b : Unit) (t : ℝ), 0 ≤ t → 0 ≤ (18 : ℝ) - feedbackControl (Measure.dirac ())
      (fun x => x ^ 2) (fun _ _ _ => 2) (fun _ _ => 2) (fun _ _ => 3) () b t :=
  (isFeedbackSolution_balanced.admissible (δ := 18) (by norm_num) (fun _ _ => le_rfl)
    (fun x y hxy => by simp only [deriv_sq]; linarith) (fun _ _ _ _ => by norm_num)
    (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num) (ibar := fun _ => 3) (Ibar := 3)
    (fun _ _ _ => le_rfl) (fun _ _ => by simp [totalInfected])
    (integrable_dirac (by simp)) (a := ()) (by norm_num)
    (fun _ _ _ => by simp only [deriv_sq]; norm_num)).2.1

/-- `ψ(x) = x² / 2` has derivative `x`. -/
theorem deriv_half_sq (x : ℝ) : deriv (fun x : ℝ => x ^ 2 / 2) x = x := by
  simp; ring

/-- On two features with `κ = 1`, `ψ(x) = x² / 2`, `γ = 0` and `β = ((10, 10), (5, 5))`, the
constant state `s = (2, 1)`, `i = (1, 2)` solves the feedback-controlled model: `I = 3`, and
`∑_{a_*} (β(a, a_*) - 3 s(a) i(a_*)) i(a_*)` is `30 - 30 = 0` and `15 - 15 = 0`. -/
theorem isFeedbackSolution_twoFeatures :
    IsFeedbackSolution μ₂ ![![10, 10], ![5, 5]] (fun _ => 0) (fun _ _ _ => 1)
      (fun x => x ^ 2 / 2) (fun a _ => ![2, 1] a) (fun a _ => ![1, 2] a) (fun _ _ => 0) := by
  refine ⟨fun a t _ => ?_, fun a t _ => ?_, fun a t _ => ?_⟩
  · refine (hasDerivAt_const t (![2, 1] a)).congr_deriv ?_
    simp only [feedbackControl, totalInfected, integral_two, deriv_half_sq]
    fin_cases a <;> norm_num
  · refine (hasDerivAt_const t (![1, 2] a)).congr_deriv ?_
    simp only [feedbackControl, totalInfected, integral_two, deriv_half_sq]
    fin_cases a <;> norm_num
  · simpa using hasDerivAt_const t (0 : ℝ)

/-! ### Homogeneous mixing -/

/-- Without susceptibles, `I(t) = 5 e^{-2 t}` solves the homogeneous-mixing model with `γ = 2`,
for any `β`, `κ` and `ψ`. -/
theorem isHomogeneousSolution_decay (β κ : ℝ) (ψ : ℝ → ℝ) :
    IsHomogeneousSolution β 2 κ ψ (fun _ => 0) (fun t => 5 * exp (-2 * t)) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩
  · simpa [homogeneousField] using hasDerivAt_const t (0 : ℝ)
  · have := (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).const_mul (5 : ℝ)
    simp only [homogeneousField]
    convert this using 1
    ring

/-- With `ψ(x) = x²`, `κ = 2`, `γ = 0` and `β = 18`, the constant state `(2, 3)` solves the
homogeneous-mixing model. -/
theorem isHomogeneousSolution_balanced :
    IsHomogeneousSolution 18 0 2 (fun x => x ^ 2) (fun _ => 2) (fun _ => 3) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩ <;>
  · simp only [homogeneousField, deriv_sq]
    norm_num
    exact hasDerivAt_const t _

/-- The one-feature feedback solution and the homogeneous-mixing solution agree. -/
example : IsFeedbackSolution (Measure.dirac ()) (fun _ _ => 18) (fun _ => 0) (fun _ _ _ => 2)
      (fun x => x ^ 2) (fun _ _ => 2) (fun _ _ => 3) (fun _ _ => 1) ↔
    IsHomogeneousSolution 18 0 2 (fun x => x ^ 2) (fun _ => 2) (fun _ => 3) ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ => (1 : ℝ)) (0 * 3) t :=
  isFeedbackSolution_dirac_iff

/-- Not a solution because of the susceptible equation alone: `(S, I) = (2, 3)` constant with
`ψ(x) = x²`, `κ = 4`, `β = 10` and `γ = 2`, where `I' = 0 = 1 · 2 · 3 - 2 · 3` but
`S' = 0 ≠ -6`. -/
example : ¬ IsHomogeneousSolution 10 2 4 (fun x => x ^ 2) (fun _ => 2) (fun _ => 3) := by
  intro h
  have hS := (h.hasDerivAt_S 0 le_rfl).unique (hasDerivAt_const 0 (2 : ℝ))
  simp only [homogeneousField, deriv_sq] at hS
  norm_num at hS

/-- The infected equation holds for the previous data. -/
example : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ : ℝ => (3 : ℝ))
    (homogeneousField 10 2 4 (fun x => x ^ 2) 2 3).2 t := by
  intro t _
  simp only [homogeneousField, deriv_sq]
  norm_num
  exact hasDerivAt_const t _

/-- Not a solution because of the infected equation alone: `S = 0` and `I = 5` constant with
`γ = 2`. -/
example : ¬ IsHomogeneousSolution 10 2 4 (fun x => x ^ 2) (fun _ => 0) (fun _ => 5) := by
  intro h
  have hI := (h.hasDerivAt_I 0 le_rfl).unique (hasDerivAt_const 0 (5 : ℝ))
  simp only [homogeneousField] at hI
  norm_num at hI

/-- The susceptible equation holds for the previous data. -/
example : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ : ℝ => (0 : ℝ))
    (homogeneousField 10 2 4 (fun x => x ^ 2) 0 5).1 t := fun t _ => by
  simpa [homogeneousField] using hasDerivAt_const t (0 : ℝ)

/-- No solution keeps `I = 3` on `[0, 1]` when `γ = 5`. -/
example (S I : ℝ → ℝ) (h : IsHomogeneousSolution 13 5 4 (fun x => x ^ 2) S I) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, I t = 3 :=
  h.not_forall_eq (by norm_num) le_rfl one_pos (by norm_num)

end DomainsTest.Biology.Epidemiology.SociallyStructuredFeedbackSIR
