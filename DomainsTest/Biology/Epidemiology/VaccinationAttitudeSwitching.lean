/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VaccinationAttitudeSwitching
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the attitude-switching SIR model

Concrete checks of `Domains.Biology.Epidemiology.VaccinationAttitudeSwitching`, unfolding the
definitions:

* the six-compartment model `p1` with `β = 6`, `γ = 2`, `μ = 1`, `φ = 3`, `θ = 4`,
  `Ψ(I) = 2 + 5 I` and `Ω(I) = 1 + 7 I`: its field at a state with distinct entries, its
  disease-free state `(0, 0 | 2/17, 12/17, 9/68, 3/68)` with `S⁰ = 14/17`, `R_v = 28/17`, and
  every block of its Jacobian; `p2` (`β = 2`, `R_v = 28/51`) and `p3` (`β = 51/14`, `R_v = 1`);
* the reduced model `m1` with `R₀ = 4`, `v = 1/2`, `h = 3`, `ε = 1/100`, `ω(Y) = 2 + Y` and
  `ψ(Y) = 1 + 3 Y`: its field, `S* = 5/12`, `R_v = 5/3`, `ω_cr = 3`, its disease-free state and
  Jacobian; `m3` (`ω(Y) = 5 + Y`, `R_v = 52/63`); `m2` with constant `Σ = 3`, whose endemic
  state at `Y = 1` is an equilibrium and at `Y = 1/2` is not;
* `omegaStar`, `ReducedParams.toParams`, `preprintOmegaCrit` and `preprintOmegaStar` at
  concrete arguments.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.VaccinationAttitudeSwitching

open Domains.Biology.Epidemiology.VaccinationAttitudeSwitching Matrix

/-! ### The six-compartment model -/

/-- **Test model with distinct rates.** `β = 6`, `γ = 2`, `μ = 1`, `φ = 3`, `θ = 4`,
`Ψ(I) = 2 + 5 I` and `Ω(I) = 1 + 7 I`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Section 2.1, Eq. (1) (the model it
instantiates). -/
noncomputable def p1 : Params where
  β := 6
  γ := 2
  μ := 1
  φ := 3
  θ := 4
  Ψ := fun I => 2 + 5 * I
  Ω := fun I => 1 + 7 * I

/-- **Test model with `R_v < 1`.** `p1` with `β = 2`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Section 2.1, Eq. (1). -/
noncomputable def p2 : Params := { p1 with β := 2 }

/-- **Test model with `R_v = 1`.** `p1` with `β = 51/14`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Section 2.1, Eq. (1). -/
noncomputable def p3 : Params := { p1 with β := 51 / 14 }

/-- **Test state with distinct entries.** `(1/10, 1/5 | 1/2, 1/4, 1/8, 1/16)`, with
prevalence `I = 3/10`.

Source: Jiang et al., arXiv:2405.03931v2 (2024), Section 2.1, Eq. (1) (a state of that
model). -/
noncomputable def x0 : Fin 2 ⊕ Fin 4 → ℝ :=
  Sum.elim ![1 / 10, 1 / 5] ![1 / 2, 1 / 4, 1 / 8, 1 / 16]

private theorem field_x0 :
    field p1 x0 = Sum.elim ![3 / 5, -3 / 20] ![-31 / 8, 61 / 40, 213 / 160, 53 / 160] := by
  funext k
  rcases k with i | j
  · fin_cases i <;> norm_num [field, p1, x0]
  · fin_cases j <;> norm_num [field, p1, x0]

private theorem dfeSusceptible_p1 : dfeSusceptible p1 = 14 / 17 := by
  norm_num [dfeSusceptible, p1]

private theorem dfe_p1 : dfe p1 = Sum.elim ![0, 0] ![2 / 17, 12 / 17, 9 / 68, 3 / 68] := by
  funext k
  rcases k with i | j
  · fin_cases i <;> simp [dfe]
  · fin_cases j <;> norm_num [dfe, dfeSusceptible_p1] <;> norm_num [p1]

/-- The closed-form disease-free state is an equilibrium, checked entry by entry. -/
example : field p1 (dfe p1) = 0 := by
  rw [dfe_p1]
  funext k
  rcases k with i | j
  · fin_cases i <;> norm_num [field, p1]
  · fin_cases j <;> norm_num [field, p1]

/-- A state with the wrong split of the susceptibles is not an equilibrium. -/
example : field p1 (Sum.elim ![0, 0] ![12 / 17, 2 / 17, 9 / 68, 3 / 68]) ≠ 0 := by
  intro h
  have := congrFun h (.inr 0)
  norm_num [field, p1] at this

private theorem reproductionNumber_p1 : reproductionNumber p1 = 28 / 17 := by
  rw [reproductionNumber, dfeSusceptible_p1]
  norm_num [p1]

private theorem reproductionNumber_p2 : reproductionNumber p2 = 28 / 51 := by
  norm_num [reproductionNumber, dfeSusceptible, p2, p1]

private theorem reproductionNumber_p3 : reproductionNumber p3 = 1 := by
  norm_num [reproductionNumber, dfeSusceptible, p3, p1]

private theorem newInfections_p1 : newInfections p1 = !![12 / 17, 12 / 17; 72 / 17, 72 / 17] := by
  rw [newInfections, dfe_p1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [p1]

private theorem transitions_p1 : transitions p1 = !![3, 0; 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitions, p1]

private theorem uninfectedBlock_p1 :
    uninfectedBlock p1 = !![-6, 1, 0, 0; 2, -2, 0, 4; 3, 0, -3, 1; 0, 0, 2, -6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [uninfectedBlock, p1]

private theorem deriv_Ψ_p1 : deriv p1.Ψ 0 = 5 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (5 : ℝ)).const_add (2 : ℝ)
  simp only [mul_one] at h
  exact h.deriv

private theorem deriv_Ω_p1 : deriv p1.Ω 0 = 7 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (7 : ℝ)).const_add (1 : ℝ)
  simp only [mul_one] at h
  exact h.deriv

private theorem couplingBlock_p1 :
    couplingBlock p1 =
      !![62 / 17, 62 / 17; -146 / 17, -146 / 17; 28 / 17, -6 / 17; 6 / 17, 40 / 17] := by
  rw [couplingBlock, dfe_p1, deriv_Ψ_p1, deriv_Ω_p1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [p1]

/-- Entries of the Jacobian from each block. -/
example : dfeJacobian p1 (.inl 0) (.inl 0) = -39 / 17 ∧ dfeJacobian p1 (.inl 0) (.inr 0) = 0 ∧
    dfeJacobian p1 (.inr 2) (.inl 0) = 28 / 17 ∧ dfeJacobian p1 (.inr 1) (.inr 3) = 4 := by
  simp only [dfeJacobian, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, newInfections_p1, transitions_p1, couplingBlock_p1, uninfectedBlock_p1]
  norm_num

/-- Above the threshold the Jacobian is not Hurwitz. -/
example : ¬ (dfeJacobian p1).IsHurwitz := by
  rw [isHurwitz_dfeJacobian_iff (by norm_num [p1]) (by norm_num [p1]) (by norm_num [p1])
    (by norm_num [p1]) (by norm_num [p1]) (by norm_num [p1]) (by norm_num [p1]),
    reproductionNumber_p1]
  norm_num

/-- Below the threshold the Jacobian is Hurwitz. -/
example : (dfeJacobian p2).IsHurwitz := by
  rw [isHurwitz_dfeJacobian_iff (by norm_num [p2, p1]) (by norm_num [p2, p1])
    (by norm_num [p2, p1]) (by norm_num [p2, p1]) (by norm_num [p2, p1]) (by norm_num [p2, p1])
    (by norm_num [p2, p1]), reproductionNumber_p2]
  norm_num

/-- At the threshold `0` is an eigenvalue. -/
example : (0 : ℂ) ∈ spectrum ℂ ((dfeJacobian p3).map (algebraMap ℝ ℂ)) :=
  zero_mem_spectrum_of_reproductionNumber (by norm_num [p3, p1]) (by norm_num [p3, p1])
    reproductionNumber_p3

/-! ### The reduced model -/

/-- **Reduced test model.** `R₀ = 4`, `v = 1/2`, `h = 3`, `ε = 1/100`, `ω(Y) = 2 + Y` and
`ψ(Y) = 1 + 3 Y`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eq. (2.8) (the model it
instantiates). -/
noncomputable def m1 : ReducedParams where
  R0 := 4
  v := 1 / 2
  h := 3
  ε := 1 / 100
  ω := fun Y => 2 + Y
  ψ := fun Y => 1 + 3 * Y

/-- **Reduced test model with `ω(0) > ω_cr`.** `m1` with `ω(Y) = 5 + Y`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eq. (2.8). -/
noncomputable def m3 : ReducedParams := { m1 with ω := fun Y => 5 + Y }

/-- **Reduced test model with constant `Σ = 3`.** `m1` with `ω(Y) = 1 + Y` and
`ψ(Y) = 2 - Y`.

Source: Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eq. (2.8). -/
noncomputable def m2 : ReducedParams := { m1 with ω := fun Y => 1 + Y, ψ := fun Y => 2 - Y }

private theorem reducedField_m1 :
    reducedField m1 (Sum.elim ![1 / 5] (Sum.elim ![1 / 3] ![1 / 2, 2])) =
      Sum.elim ![20] (Sum.elim ![3 / 5] ![-2 / 5, 10]) := by
  funext k
  rcases k with i | j | l
  · fin_cases i
    norm_num [reducedField, m1]
  · fin_cases j
    norm_num [reducedField, m1]
  · fin_cases l <;> norm_num [reducedField, m1]

private theorem reducedSusceptible_m1 : reducedSusceptible m1 = 5 / 12 := by
  norm_num [reducedSusceptible, m1]

private theorem reducedReproductionNumber_m1 : reducedReproductionNumber m1 = 5 / 3 := by
  norm_num [reducedReproductionNumber, m1]

private theorem reducedReproductionNumber_m3 : reducedReproductionNumber m3 = 52 / 63 := by
  norm_num [reducedReproductionNumber, m3, m1]

private theorem omegaCrit_m1 : omegaCrit m1 = 3 := by
  norm_num [omegaCrit, m1]

private theorem omegaCrit_m3 : omegaCrit m3 = 84 / 19 := by
  norm_num [omegaCrit, m3, m1]

private theorem reducedDfe_m1 :
    reducedDfe m1 = Sum.elim ![0] (Sum.elim ![1 / 2] ![5 / 12, 5 / 3]) := by
  funext k
  rcases k with i | j | l
  · fin_cases i
    rfl
  · fin_cases j
    norm_num [reducedDfe, m1]
  · fin_cases l
    · exact reducedSusceptible_m1
    · change m1.ω 0 * reducedSusceptible m1 / m1.v = 5 / 3
      rw [reducedSusceptible_m1]
      norm_num [m1]

/-- The disease-free state of `m1` is an equilibrium, checked entry by entry. -/
example : reducedField m1 (reducedDfe m1) = 0 := by
  rw [reducedDfe_m1]
  funext k
  rcases k with i | j | l
  · fin_cases i
    norm_num [reducedField, m1]
  · fin_cases j
    norm_num [reducedField, m1]
  · fin_cases l <;> norm_num [reducedField, m1]

private theorem omegaStar_value : omegaStar 3 4 3 2 = 5 / 2 := by
  norm_num [omegaStar]

private theorem omegaStar_ne : omegaStar 3 4 3 2 ≠ omegaStar 3 4 3 1 := by
  norm_num [omegaStar]

private theorem deriv_ω_m1 : deriv m1.ω 0 = 1 := by
  have h := (hasDerivAt_id (0 : ℝ)).const_add (2 : ℝ)
  exact h.deriv

private theorem deriv_ψ_m1 : deriv m1.ψ 0 = 3 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)).const_add (1 : ℝ)
  simp only [mul_one] at h
  exact h.deriv

/-- Entries of the reduced Jacobian from each block. -/
example : reducedJacobian m1 (.inl 0) (.inl 0) = 200 / 3 ∧
    reducedJacobian m1 (.inr (.inl 0)) (.inl 0) = -1 ∧
    reducedJacobian m1 (.inr (.inr 0)) (.inl 0) = -5 / 3 ∧
    reducedJacobian m1 (.inr (.inr 1)) (.inl 0) = 125 / 3 ∧
    reducedJacobian m1 (.inr (.inl 0)) (.inr (.inl 0)) = -4 ∧
    reducedJacobian m1 (.inr (.inr 0)) (.inr (.inl 0)) = -3 ∧
    reducedJacobian m1 (.inr (.inr 0)) (.inr (.inr 1)) = -1 / 2 ∧
    reducedJacobian m1 (.inr (.inr 1)) (.inr (.inr 0)) = 200 ∧
    reducedJacobian m1 (.inr (.inr 1)) (.inr (.inr 1)) = -50 ∧
    reducedJacobian m1 (.inl 0) (.inr (.inr 0)) = 0 := by
  simp only [reducedJacobian, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, reducedSusceptible_m1, deriv_ω_m1, deriv_ψ_m1, Matrix.of_apply]
  norm_num [m1]

/-- Below the critical rate the reduced Jacobian is not Hurwitz. -/
example : ¬ (reducedJacobian m1).IsHurwitz := by
  rw [isHurwitz_reducedJacobian_iff (by norm_num [m1]) (by norm_num [m1]) (by norm_num [m1])
    (by norm_num [m1]) (by norm_num [m1]), reducedReproductionNumber_m1]
  norm_num

/-- Above the critical rate the reduced Jacobian is Hurwitz. -/
example : (reducedJacobian m3).IsHurwitz := by
  rw [isHurwitz_reducedJacobian_iff_omegaCrit_lt (by norm_num [m3, m1]) (by norm_num [m3, m1])
    (by norm_num [m3, m1]) (by norm_num [m3, m1]) (by norm_num [m3, m1]) (by norm_num [m3, m1]),
    omegaCrit_m3]
  norm_num [m3]

private theorem endemicState_m2 :
    endemicState m2 1 = Sum.elim ![1] (Sum.elim ![1 / 2] ![1 / 4, 1]) := by
  funext k
  rcases k with i | j | l
  · fin_cases i
    rfl
  · fin_cases j
    norm_num [endemicState, m2, m1]
  · fin_cases l <;> norm_num [endemicState, m2, m1]

/-- The endemic state of `m2` at `Y = 1` is an equilibrium, checked entry by entry. -/
example : reducedField m2 (endemicState m2 1) = 0 := by
  rw [endemicState_m2]
  funext k
  rcases k with i | j | l
  · fin_cases i
    norm_num [reducedField, m2, m1]
  · fin_cases j
    norm_num [reducedField, m2, m1]
  · fin_cases l <;> norm_num [reducedField, m2, m1]

/-- At `Y = 1/2` the endemic state of `m2` is not an equilibrium. -/
example : reducedField m2 (endemicState m2 (1 / 2)) ≠ 0 := by
  intro h
  have := congrFun h (.inr (.inr 0))
  norm_num [reducedField, endemicState, m2, m1] at this

/-- The six-compartment parameters of `m1`. -/
example : m1.toParams.β = 4 ∧ m1.toParams.γ = 99 / 100 ∧ m1.toParams.μ = 1 / 100 ∧
    m1.toParams.φ = 1 / 2 ∧ m1.toParams.θ = 3 / 100 ∧ m1.toParams.Ψ (1 / 100) = 1 / 25 ∧
    m1.toParams.Ω (1 / 100) = 3 / 100 := by
  norm_num [ReducedParams.toParams, m1]

private theorem preprintOmegaCrit_value : preprintOmegaCrit 3 4 50 3 = 648 / 209 := by
  norm_num [preprintOmegaCrit]

private theorem preprintOmegaStar_value : preprintOmegaStar 3 4 50 3 2 = 112 / 43 := by
  norm_num [preprintOmegaStar]

end DomainsTest.Biology.Epidemiology.VaccinationAttitudeSwitching
