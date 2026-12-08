/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SterileInsectRelease
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the sterile insect release model

Three parameter sets: `P` (`βE = 6`, `K = 2`, `νE = 1`, `ν = 1/3`, `δE = 1`, `δM = 3`,
`δF = 1/2`, `δs = 5`, `γ = 1/4`, so `𝒩 = 2` and the positive equilibrium is `(1, 2/9, 2/3)`),
`Q` (`βE = 1`, `K = 3`, `νE = 2`, `ν = 1/4`, `δE = 1`, `δM = 1/2`, `δF = 1`, `δs = 2`,
`γ = 2`, so `𝒩 = 1/6`, and the formula of `positiveEquilibrium` gives `(-15, -45, -15/2)`, an
equilibrium outside the nonnegative orthant) and `R` (`P` with `δM = 5` and `δs = 9`). Every
definition is evaluated by unfolding it, with positive and negative instances; the solution
predicates are checked on equilibria, on a decaying sterile-male population, on releases into an
empty habitat, on a stationary observer with nonzero estimates, on a solution of (2) for `R` that
starts beyond the carrying capacity and so solves neither (16a) nor (16b), and on functions that
break exactly one clause.
-/

@[expose] public section

open Real Set
open Domains.Biology.Epidemiology.SterileInsectRelease

namespace DomainsTest.Biology.Epidemiology.SterileInsectRelease

/-- **Test parameters with `𝒩 = 2`.** `βE = 6`, `K = 2`, `νE = 1`, `ν = 1/3`, `δE = 1`,
`δM = 3`, `δF = 1/2`, `δs = 5`, `γ = 1/4`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eqs. (1) and (2). -/
noncomputable def P : Params where
  βE := 6
  K := 2
  νE := 1
  ν := 1 / 3
  δE := 1
  δM := 3
  δF := 1 / 2
  δs := 5
  γ := 1 / 4
  βE_pos := by norm_num
  K_pos := by norm_num
  νE_pos := by norm_num
  ν_pos := by norm_num
  ν_lt_one := by norm_num
  δE_pos := by norm_num
  δM_pos := by norm_num
  δF_pos := by norm_num
  δs_pos := by norm_num
  γ_pos := by norm_num

/-- **Test parameters with `𝒩 = 1/6`.** `βE = 1`, `K = 3`, `νE = 2`, `ν = 1/4`, `δE = 1`,
`δM = 1/2`, `δF = 1`, `δs = 2`, `γ = 2`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eqs. (1) and (2). -/
noncomputable def Q : Params where
  βE := 1
  K := 3
  νE := 2
  ν := 1 / 4
  δE := 1
  δM := 1 / 2
  δF := 1
  δs := 2
  γ := 2
  βE_pos := by norm_num
  K_pos := by norm_num
  νE_pos := by norm_num
  ν_pos := by norm_num
  ν_lt_one := by norm_num
  δE_pos := by norm_num
  δM_pos := by norm_num
  δF_pos := by norm_num
  δs_pos := by norm_num
  γ_pos := by norm_num

/-! ### Fields and numbers -/

example : offspringNumber P = 2 := by norm_num [offspringNumber, P]
example : offspringNumber Q = 1 / 6 := by norm_num [offspringNumber, Q]

example : aquaticField P 1 3 = 7 := by norm_num [aquaticField, P]
example : aquaticField P 3 1 = -9 := by norm_num [aquaticField, P]
example : maleField P 3 2 = -4 := by norm_num [maleField, P]
example : femaleField P 3 1 = 1 / 2 := by norm_num [femaleField, P]

example : matingFraction P 2 4 = 2 / 3 := by norm_num [matingFraction, P]
example : matingFraction P 4 2 = 8 / 9 := by norm_num [matingFraction, P]
example : matingFraction P 0 0 = 0 := by simp [matingFraction]

example : controlledFemaleField P 3 2 1 4 = 1 / 6 := by
  norm_num [controlledFemaleField, matingFraction, P]
example : sterileField P 7 1 = 2 := by norm_num [sterileField, P]

example : apparentNumber P 2 4 = 4 / 3 := by
  norm_num [apparentNumber, offspringNumber, matingFraction, P]

/- `maleField P 6 1 = 1 > 0` and `maleField P 3 1 = -1 < 0`. -/
example : feedbackBound P 3 2 6 1 2 = 15 := by norm_num [feedbackBound, maleField, P]
example : feedbackBound P 3 2 3 1 2 = 12 := by norm_num [feedbackBound, maleField, P]

example : clampedAquaticField P 3 1 = -6 := by norm_num [clampedAquaticField, P]
example : clampedAquaticField P 1 3 = 7 := by norm_num [clampedAquaticField, P]

example : observerMaleField P 2 5 3 1 2 = 3 := by norm_num [observerMaleField, maleField, P]

example : positiveEquilibrium P = (1, 2 / 9, 2 / 3) := by
  norm_num [positiveEquilibrium, offspringNumber, P]
example : positiveEquilibrium Q = (-15, -45, -15 / 2) := by
  norm_num [positiveEquilibrium, offspringNumber, Q]

/-! ### Equilibria -/

example : IsEquilibrium P 1 (2 / 9) (2 / 3) := by
  norm_num [IsEquilibrium, aquaticField, maleField, femaleField, P]
example : IsEquilibrium P 0 0 0 := by
  norm_num [IsEquilibrium, aquaticField, maleField, femaleField]
example : IsEquilibrium Q (-15) (-45) (-15 / 2) := by
  norm_num [IsEquilibrium, aquaticField, maleField, femaleField, Q]

/- Each negative instance breaks exactly one of the three equations. -/
example : ¬ IsEquilibrium P 2 (4 / 9) (4 / 3) := by
  norm_num [IsEquilibrium, aquaticField, maleField, femaleField, P]
example : ¬ IsEquilibrium P 1 1 (2 / 3) := by
  norm_num [IsEquilibrium, aquaticField, maleField, femaleField, P]
example : ¬ IsEquilibrium P (1 / 2) (1 / 9) (2 / 9) := by
  norm_num [IsEquilibrium, aquaticField, maleField, femaleField, P]

example : 0 < (positiveEquilibrium P).1 :=
  (positiveEquilibrium_pos (by norm_num [offspringNumber, P])).1

example : IsEquilibrium P 1 (2 / 9) (2 / 3) := by
  rw [isEquilibrium_iff_of_one_lt_offspringNumber (by norm_num [offspringNumber, P])
    (by norm_num)]
  right
  norm_num [positiveEquilibrium, offspringNumber, P]

/-! ### Solutions -/

private lemma deriv_eq_zero_of_const {c d : ℝ}
    (h : HasDerivWithinAt (fun _ : ℝ => c) d (Ici 0) 1) : d = 0 :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 1 (by norm_num)) h
    (hasDerivWithinAt_const _ _ _)

/-- **The positive equilibrium of `P` is a constant solution.** The constant functions
`(1, 2/9, 2/3)` solve the uncontrolled system with parameters `P`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1 and Eq. (3). -/
theorem isSolution_equilibrium :
    IsSolution P (fun _ => 1) (fun _ => 2 / 9) (fun _ => 2 / 3) := by
  intro t _
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
    norm_num [aquaticField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 9 : ℝ) using 1
    norm_num [maleField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 3 : ℝ) using 1
    norm_num [femaleField, P]

/-- **The extinction state is a constant solution.** The zero functions solve the uncontrolled
system with parameters `P`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1. -/
theorem isSolution_zero : IsSolution P (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro t _
  refine ⟨?_, ?_, ?_, le_rfl, le_rfl, le_rfl⟩ <;>
    convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1 <;>
    simp [aquaticField, maleField, femaleField]

/- The equilibrium of `Q` outside the orthant solves the equations but is not a solution. -/
example : ¬ IsSolution Q (fun _ => -15) (fun _ => -45) (fun _ => -15 / 2) := by
  intro h
  have := (h 0 le_rfl).2.2.2.1
  norm_num at this

/- A constant state that breaks the male equation. -/
example : ¬ IsSolution P (fun _ => 1) (fun _ => 1) (fun _ => 2 / 3) := by
  intro h
  have := deriv_eq_zero_of_const (h 1 zero_le_one).2.1
  norm_num [maleField, P] at this

/-- **The positive equilibrium without releases is a controlled solution.** With `u = 0` and
`Ms = 0`, the constant functions `(1, 2/9, 2/3)` solve the controlled system with parameters
`P`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2). -/
theorem isControlledSolution_equilibrium :
    IsControlledSolution P (fun _ => 0) (fun _ => 1) (fun _ => 2 / 9) (fun _ => 2 / 3)
      (fun _ => 0) := by
  intro t _
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, le_rfl⟩
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
    norm_num [aquaticField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 9 : ℝ) using 1
    norm_num [maleField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 3 : ℝ) using 1
    norm_num [controlledFemaleField, matingFraction, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    norm_num [sterileField]

/-- **Unreplenished sterile males decay exponentially.** With `u = 0` and no wild population,
`Ms(t) = e^{-5 t}` solves the controlled system with parameters `P`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2d). -/
theorem isControlledSolution_decay :
    IsControlledSolution P (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun t => exp (-5 * t)) := by
  intro t _
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, le_rfl, le_rfl, le_rfl, (exp_pos _).le⟩
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    simp [aquaticField]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    simp [maleField]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    simp [controlledFemaleField, matingFraction]
  · exact (((hasDerivAt_id' t).const_mul (-5)).exp.hasDerivWithinAt).congr_deriv
      (by norm_num [sterileField, P]; ring)

/- `Ms = e^{-6 t}` solves its equation only with the negative rate `u = -e^{-6 t}`. -/
example : ¬ IsControlledSolution P (fun t => -exp (-6 * t)) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun t => exp (-6 * t)) := by
  intro h
  have := (h 0 le_rfl).1
  norm_num at this

/- One sterile male, `Ms = 1`, makes female recruitment smaller than at the equilibrium. -/
example : ¬ IsControlledSolution P (fun _ => 5) (fun _ => 1) (fun _ => 2 / 9) (fun _ => 2 / 3)
    (fun _ => 1) := by
  intro h
  have := deriv_eq_zero_of_const (h 1 zero_le_one).2.2.2.1
  norm_num [controlledFemaleField, matingFraction, P] at this

/-- **The positive equilibrium solves the clamped system.** With `u = 0` and `Ms = 0`, the
constant functions `(1, 2/9, 2/3)`, which have `E = 1 ≤ K = 2`, solve the clamped system with
parameters `P`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Eq. (16a). -/
theorem isClampedSolution_equilibrium :
    IsClampedSolution P (fun _ => 0) (fun _ => 1) (fun _ => 2 / 9) (fun _ => 2 / 3)
      (fun _ => 0) := by
  intro t _
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, le_rfl⟩
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
    norm_num [clampedAquaticField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 9 : ℝ) using 1
    norm_num [maleField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 3 : ℝ) using 1
    norm_num [controlledFemaleField, matingFraction, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    norm_num [sterileField]

example : ¬ IsClampedSolution P (fun t => -exp (-6 * t)) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun t => exp (-6 * t)) := by
  intro h
  have := (h 0 le_rfl).1
  norm_num at this

/-- **A stationary interval observer.** With gain `1`, measured count `5`, release rate `5`
and sterile-male estimate `1`, the male estimate `1` is stationary, `-3 · 1 + 1 · (5 - 1 - 1) = 0`,
and so is the sterile-male estimate, `5 - 5 · 1 = 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Eq. (16b). -/
theorem isObserver_stationary :
    IsObserver P 1 (fun _ => 5) (fun _ => 5) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 1) := by
  intro t _
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    simp [clampedAquaticField]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
    norm_num [observerMaleField, maleField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    simp [controlledFemaleField, matingFraction]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
    norm_num [sterileField, P]

/- With gain `2` the same male estimate would grow: `-3 + 2 · 3 = 3`. -/
example : ¬ IsObserver P 2 (fun _ => 5) (fun _ => 5) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 1) := by
  intro h
  have := deriv_eq_zero_of_const (h 1 zero_le_one).2.1
  norm_num [observerMaleField, maleField, P] at this

/- Without releases the sterile-male estimate `1` would decay: `0 - 5 · 1 = -5`. -/
example : ¬ IsObserver P 1 (fun _ => 0) (fun _ => 5) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 1) := by
  intro h
  have := deriv_eq_zero_of_const (h 1 zero_le_one).2.2.2
  norm_num [sterileField, P] at this

/-! ### Exponential convergence -/

example : ConvergesExp (fun t => exp (-t)) (fun t => 2 * exp (-2 * t)) (fun _ => 0) := by
  refine ⟨2, 1, one_pos, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [abs_of_pos (exp_pos _)]
    have := exp_pos (-t)
    have h : -1 * t = -t := by ring
    rw [h]
    linarith
  · rw [abs_of_pos (by positivity)]
    have : exp (-2 * t) ≤ exp (-1 * t) := exp_le_exp.2 (by linarith)
    linarith
  · simp only [abs_zero]
    positivity

private lemma not_exp_bound_one {C lam : ℝ} (hlam : 0 < lam)
    (h : ∀ t, 0 ≤ t → |(1 : ℝ)| ≤ C * exp (-lam * t)) : False := by
  have h1 := h (|C| / lam) (by positivity)
  have he : -lam * (|C| / lam) = -|C| := by field_simp
  rw [he, abs_one] at h1
  have h2 : |C| + 1 ≤ exp |C| := by linarith [add_one_le_exp |C|]
  have h3 : C * exp (-|C|) ≤ |C| * exp (-|C|) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le
  have h4 : |C| * exp (-|C|) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith
  linarith

example : ¬ ConvergesExp (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  rintro ⟨C, lam, hlam, h⟩
  exact not_exp_bound_one hlam fun t ht => (h t ht).1
example : ¬ ConvergesExp (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
  rintro ⟨C, lam, hlam, h⟩
  exact not_exp_bound_one hlam fun t ht => (h t ht).2.1
example : ¬ ConvergesExp (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  rintro ⟨C, lam, hlam, h⟩
  exact not_exp_bound_one hlam fun t ht => (h t ht).2.2

/-! ### The theorems on the test parameters -/

example : ConvergesExp (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  isControlledSolution_decay.convergesExp_of_apparentNumber_le (θ := 1 / 2) (T := 0)
    (by norm_num) (by norm_num) le_rfl fun t _ => by
      norm_num [apparentNumber, matingFraction]

/-! ### The clamp, the release rate and the observer estimates -/

/-- **Test parameters with `𝒩 = 2` and faster male mortalities.** As `P`, but with `δM = 5`
and `δs = 9`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eqs. (1) and (2). -/
noncomputable def R : Params where
  βE := 6
  K := 2
  νE := 1
  ν := 1 / 3
  δE := 1
  δM := 5
  δF := 1 / 2
  δs := 9
  γ := 1 / 4
  βE_pos := by norm_num
  K_pos := by norm_num
  νE_pos := by norm_num
  ν_pos := by norm_num
  ν_lt_one := by norm_num
  δE_pos := by norm_num
  δM_pos := by norm_num
  δF_pos := by norm_num
  δs_pos := by norm_num
  γ_pos := by norm_num

private lemma hasDerivAt_mul_exp (b c t : ℝ) :
    HasDerivAt (fun x : ℝ => b * exp (c * x)) (b * (c * exp (c * t))) t :=
  (((hasDerivAt_id' t).const_mul c).exp.const_mul b).congr_deriv (by ring)

private lemma exp_mul_eight (t : ℝ) : exp (-8 * t) = exp (-4 * t) * exp (-4 * t) := by
  rw [← exp_add]; ring_nf

private lemma eq_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {d d' : ℝ}
    (h : HasDerivWithinAt f d (Ici 0) 0) (h' : HasDerivWithinAt f d' (Ici 0) 0) : d = d' :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.2 le_rfl)) h h'

/-- **A controlled solution that starts beyond the carrying capacity.** With parameters `R`,
`E(t) = 1 + 2e^{-4t}` (so `E(0) = 3 > K = 2`), `M(t) = 2/15 + (4/3) e^{-4t}`, `F ≡ 2/3`,
`Ms(t) = (16/15) e^{-4t} + (32/3) e^{-8t}` and the release rate
`u(t) = (16/3) e^{-4t} + (32/3) e^{-8t}` solve the controlled system (2): the sterile males
keep `E M / (M + γ Ms) = 1`, so `F` stays at `2/3`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2). -/
theorem isControlledSolution_above_capacity :
    IsControlledSolution R (fun t => 16 / 3 * exp (-4 * t) + 32 / 3 * exp (-8 * t))
      (fun t => 1 + 2 * exp (-4 * t)) (fun t => 2 / 15 + 4 / 3 * exp (-4 * t))
      (fun _ => 2 / 3) (fun t => 16 / 15 * exp (-4 * t) + 32 / 3 * exp (-8 * t)) := by
  intro t _
  have hx := exp_pos (-4 * t)
  have h8 := exp_mul_eight t
  refine ⟨by positivity, ?_, ?_, ?_, ?_, by positivity, by positivity, by norm_num,
    by positivity⟩
  · refine ((hasDerivAt_mul_exp 2 (-4) t).const_add 1).hasDerivWithinAt.congr_deriv ?_
    norm_num [aquaticField, R]
    ring
  · refine ((hasDerivAt_mul_exp (4 / 3) (-4) t).const_add (2 / 15)).hasDerivWithinAt.congr_deriv ?_
    norm_num [maleField, R]
    ring
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 3 : ℝ) using 1
    simp only [controlledFemaleField, matingFraction, R]
    rw [h8]
    have hD : 0 < 2 / 15 + 4 / 3 * exp (-4 * t) +
        1 / 4 * (16 / 15 * exp (-4 * t) + 32 / 3 * (exp (-4 * t) * exp (-4 * t))) := by
      positivity
    field_simp
    ring
  · refine ((hasDerivAt_mul_exp (16 / 15) (-4) t).add
      (hasDerivAt_mul_exp (32 / 3) (-8) t)).hasDerivWithinAt.congr_deriv ?_
    simp only [sterileField, R]
    rw [h8]
    ring

/- The same functions do not solve the clamped system (16a): at `t = 0`, where
`E = 3 > K = 2`, the clamped aquatic field is `-6`, while `E'(0) = -8`. -/
example : ¬ IsClampedSolution R (fun t => 16 / 3 * exp (-4 * t) + 32 / 3 * exp (-8 * t))
      (fun t => 1 + 2 * exp (-4 * t)) (fun t => 2 / 15 + 4 / 3 * exp (-4 * t))
      (fun _ => 2 / 3) (fun t => 16 / 15 * exp (-4 * t) + 32 / 3 * exp (-8 * t)) := by
  intro h
  have := eq_of_hasDerivWithinAt_zero (h 0 le_rfl).2.1
    ((hasDerivAt_mul_exp 2 (-4) 0).const_add 1).hasDerivWithinAt
  norm_num [clampedAquaticField, R] at this

/- Nor are they a trajectory of the interval observer (16b), for the same reason. -/
example : ¬ IsObserver R 1 (fun t => 16 / 3 * exp (-4 * t) + 32 / 3 * exp (-8 * t))
    (fun t => 2 / 15 + 4 / 3 * exp (-4 * t) + (16 / 15 * exp (-4 * t) + 32 / 3 * exp (-8 * t)))
    (fun t => 1 + 2 * exp (-4 * t)) (fun t => 2 / 15 + 4 / 3 * exp (-4 * t))
    (fun _ => 2 / 3) (fun t => 16 / 15 * exp (-4 * t) + 32 / 3 * exp (-8 * t)) := by
  intro h
  have := eq_of_hasDerivWithinAt_zero (h 0 le_rfl).1
    ((hasDerivAt_mul_exp 2 (-4) 0).const_add 1).hasDerivWithinAt
  norm_num [clampedAquaticField, R] at this

/-- **Releases into an empty habitat.** With `u ≡ 5`, `Ms ≡ 1` and no wild population, the
sterile males are stationary, `5 - 5 · 1 = 0`, in the controlled and in the clamped system with
parameters `P`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2d), and Section VI-B, Eq. (16a). -/
theorem isControlledSolution_release_and_isClampedSolution_release :
    IsControlledSolution P (fun _ => 5) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) ∧
      IsClampedSolution P (fun _ => 5) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  constructor
  · intro t _
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, le_rfl, le_rfl, le_rfl, zero_le_one⟩
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
      simp [aquaticField]
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
      simp [maleField]
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
      simp [controlledFemaleField, matingFraction]
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
      norm_num [sterileField, P]
  · intro t _
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, le_rfl, le_rfl, le_rfl, zero_le_one⟩
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
      simp [clampedAquaticField]
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
      simp [maleField]
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
      simp [controlledFemaleField, matingFraction]
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
      norm_num [sterileField, P]

/-- **A stationary interval observer with nonzero estimates.** With gain `1`, measured count
`17/3`, release rate `10`, `EU = 1/2`, `MU = 1`, `FU = 2/9` and `MsL = 2`, every observer field
vanishes for the parameters `P`: `6 (2/9) (3/4) - 2 (1/2) = 0`, `1/3 - 3 + (17/3 - 2 - 1) = 0`,
`(1/3) (1/2) (1 / (1 + 1/2)) - (1/2) (2/9) = 0` and `10 - 5 · 2 = 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Eq. (16b). -/
theorem isObserver_stationary_estimates :
    IsObserver P 1 (fun _ => 10) (fun _ => 17 / 3) (fun _ => 1 / 2) (fun _ => 1) (fun _ => 2 / 9)
      (fun _ => 2) := by
  intro t _
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 / 2 : ℝ) using 1
    norm_num [clampedAquaticField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1
    norm_num [observerMaleField, maleField, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 / 9 : ℝ) using 1
    norm_num [controlledFemaleField, matingFraction, P]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (2 : ℝ) using 1
    norm_num [sterileField, P]

end DomainsTest.Biology.Epidemiology.SterileInsectRelease
