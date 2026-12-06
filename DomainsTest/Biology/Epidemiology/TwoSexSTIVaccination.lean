/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TwoSexSTIVaccination

/-!
# Tests for the two-sex STI vaccination model

Concrete checks of `Domains.Biology.Epidemiology.TwoSexSTIVaccination`, unfolding the
definitions:

* the parameters `P` with `d_f = 2`, `d_m = 3`, `ε_f = 1/3`, `ε_m = 3/4`, `θ_f = 6`, `θ_m = 11`,
  `α_f = 7`, `α_m = 13`, `β_{f→m} = 17`, `β_{m→f} = 19`, `N_f^* = 23`, `N_m^* = 29` and the
  vaccination rates `u_f = 31`, `u_m = 41`: the forces of infection and the vector field at a state
  with distinct entries, the fractions `s_f⁰ = 8/39`, `v_f⁰ = 31/39`, `s_m⁰ = 14/55`,
  `v_m⁰ = 41/55`, the effective fractions `86/117` and `97/220`, the disease-free equilibrium,
  `F`, `V`, `K = F V⁻¹`, `R_c² = 1347233/1853280` and `R₀² = 323/144`;
* the rate functions and the uninfected block at distinct arguments, and the Jacobian applied
  to a vector with distinct entries;
* admissibility: `P` and two boundary parameter sets are admissible, and fourteen parameter
  sets, each violating one condition of `Params.Valid`, are not;
* the feasible region: a member with a zero entry, and six states each failing one condition;
* `R_c < 1` for `P` with vaccination and `R₀ > 1` for `P`, with the two halves of Theorem 1
  instantiated.
-/

@[expose] public section

open Matrix

namespace DomainsTest.Biology.Epidemiology.TwoSexSTIVaccination

open Domains.Biology.Epidemiology.TwoSexSTIVaccination

/-- **Test parameters with distinct rates.** `d_f = 2`, `d_m = 3`, `ε_f = 1/3`, `ε_m = 3/4`,
`θ_f = 6`, `θ_m = 11`, `α_f = 7`, `α_m = 13`, `β_{f→m} = 17`, `β_{m→f} = 19`, `N_f^* = 23`,
`N_m^* = 29`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1)–(2) (the model it instantiates). -/
noncomputable def P : Params := ⟨2, 3, 1 / 3, 3 / 4, 6, 11, 7, 13, 17, 19, 23, 29⟩

/-- **Test state with distinct entries.** `(I_f, I_m) = (43, 47)`, `(S_f, V_f) = (53, 59)` and
`(S_m, V_m) = (61, 67)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1) (a state of the model). -/
def X : Idx → ℝ := Sum.elim ![43, 47] (Sum.elim ![53, 59] ![61, 67])

/-- **Test vector with distinct entries.** `(2, 3)` on the infected classes, `(5, 7)` on
`(S_f, V_f)` and `(11, 13)` on `(S_m, V_m)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Theorem 1 (a direction in the state space of the linearization). -/
def V6 : Idx → ℝ := Sum.elim ![2, 3] (Sum.elim ![5, 7] ![11, 13])

/-! ### Admissible parameters -/

/-- **The test parameters are admissible.** `P` satisfies every condition of `Params.Valid`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.1 (nonnegative parameters, `ε_k ∈ [0, 1]`). -/
private theorem P_valid : P.Valid := by
  constructor <;> norm_num [P]

/-- A boundary admissible set: `ε_f = 0`, `ε_m = 1` and zero waning, recovery and transmission
rates. -/
example : Params.Valid ⟨2, 3, 0, 1, 0, 0, 0, 0, 0, 0, 23, 29⟩ := by
  constructor <;> norm_num

/-- A boundary admissible set: `ε_f = 1` and `ε_m = 0`. -/
example : Params.Valid ⟨2, 3, 1, 0, 6, 11, 7, 13, 17, 19, 23, 29⟩ := by
  constructor <;> norm_num

/-- `d_f = 0` is not admissible. -/
example : ¬ Params.Valid ⟨0, 3, 1 / 3, 3 / 4, 6, 11, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.df_pos
  norm_num at this

/-- `d_m = 0` is not admissible. -/
example : ¬ Params.Valid ⟨2, 0, 1 / 3, 3 / 4, 6, 11, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.dm_pos
  norm_num at this

/-- `ε_f = -1/2` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, -1 / 2, 3 / 4, 6, 11, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.εf_nonneg
  norm_num at this

/-- `ε_f = 3/2` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 3 / 2, 3 / 4, 6, 11, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.εf_le_one
  norm_num at this

/-- `ε_m = -1/2` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, -1 / 2, 6, 11, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.εm_nonneg
  norm_num at this

/-- `ε_m = 3/2` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 2, 6, 11, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.εm_le_one
  norm_num at this

/-- `θ_f = -1` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, -1, 11, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.θf_nonneg
  norm_num at this

/-- `θ_m = -1` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, 6, -1, 7, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.θm_nonneg
  norm_num at this

/-- `α_f = -1` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, 6, 11, -1, 13, 17, 19, 23, 29⟩ := fun h => by
  have := h.αf_nonneg
  norm_num at this

/-- `α_m = -1` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, 6, 11, 7, -1, 17, 19, 23, 29⟩ := fun h => by
  have := h.αm_nonneg
  norm_num at this

/-- `β_{f→m} = -1` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, 6, 11, 7, 13, -1, 19, 23, 29⟩ := fun h => by
  have := h.βfm_nonneg
  norm_num at this

/-- `β_{m→f} = -1` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, 6, 11, 7, 13, 17, -1, 23, 29⟩ := fun h => by
  have := h.βmf_nonneg
  norm_num at this

/-- `N_f^* = 0` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, 6, 11, 7, 13, 17, 19, 0, 29⟩ := fun h => by
  have := h.Nf_pos
  norm_num at this

/-- `N_m^* = 0` is not admissible. -/
example : ¬ Params.Valid ⟨2, 3, 1 / 3, 3 / 4, 6, 11, 7, 13, 17, 19, 23, 0⟩ := fun h => by
  have := h.Nm_pos
  norm_num at this

/-! ### The model -/

/-- `λ_{m→f} = 19 · 47 / 29` at `X`. -/
example : forceOnFemales P X = 893 / 29 := by
  norm_num [forceOnFemales, P, X]

/-- `λ_{f→m} = 17 · 43 / 23` at `X`. -/
example : forceOnMales P X = 731 / 23 := by
  norm_num [forceOnMales, P, X]

/-- The infected rate at distinct arguments: `2 (11 + 2/3 · 13) - (5 + 7) · 17`. -/
example : infectedRate 2 (1 / 3) 5 7 11 13 17 = -494 / 3 := by
  norm_num [infectedRate]

/-- The susceptible rate at distinct arguments:
`3 · 29 - (2 + 5 + 3) · 31 + 7 · 37 + 11 · 41`. -/
example : susceptibleRate 2 5 3 29 7 11 31 41 37 = 487 := by
  norm_num [susceptibleRate]

/-- The vaccinated rate at distinct arguments: `5 · 31 - (2/3) · 2 · 41 - (3 + 11) · 41`. -/
example : vaccinatedRate 2 5 (1 / 3) 3 11 31 41 = -1421 / 3 := by
  norm_num [vaccinatedRate]

/-- The vector field at `X` with `u_f = 31`, `u_m = 41`, entry by entry. -/
example : field P 31 41 X = Sum.elim ![213692 / 87, 158157 / 92]
    (Sum.elim ![-77721 / 29, -3497 / 87] ![-73318 / 23, 94819 / 92]) := by
  funext i
  rcases i with i | i | i <;> fin_cases i <;>
    norm_num [field, infectedRate, susceptibleRate, vaccinatedRate, forceOnFemales,
      forceOnMales, P, X]

/-- A feasible state for `P` with a zero entry. -/
example : (Sum.elim ![5, 5] (Sum.elim ![10, 8] ![24, 0]) : Idx → ℝ) ∈ feasibleRegion P := by
  norm_num [feasibleRegion, Sum.forall, Fin.forall_fin_two, P]

/-- A state with the right totals but a negative entry is not feasible. -/
example : (Sum.elim ![-1, 5] (Sum.elim ![24, 0] ![24, 0]) : Idx → ℝ) ∉ feasibleRegion P := by
  norm_num [feasibleRegion, Sum.forall, Fin.forall_fin_two, P]

/-- A nonnegative state with the wrong female total is not feasible. -/
example : (Sum.elim ![6, 5] (Sum.elim ![10, 8] ![24, 0]) : Idx → ℝ) ∉ feasibleRegion P := by
  norm_num [feasibleRegion, Sum.forall, Fin.forall_fin_two, P]

/-- A nonnegative state with the wrong male total is not feasible. -/
example : (Sum.elim ![5, 6] (Sum.elim ![10, 8] ![24, 0]) : Idx → ℝ) ∉ feasibleRegion P := by
  norm_num [feasibleRegion, Sum.forall, Fin.forall_fin_two, P]

/-- A nonnegative state with too small a female total is not feasible. -/
example : (Sum.elim ![4, 5] (Sum.elim ![10, 8] ![24, 0]) : Idx → ℝ) ∉ feasibleRegion P := by
  norm_num [feasibleRegion, Sum.forall, Fin.forall_fin_two, P]

/-- A nonnegative state with too small a male total is not feasible. -/
example : (Sum.elim ![5, 4] (Sum.elim ![10, 8] ![24, 0]) : Idx → ℝ) ∉ feasibleRegion P := by
  norm_num [feasibleRegion, Sum.forall, Fin.forall_fin_two, P]

/-- A state with the right totals but a negative vaccinated entry is not feasible. -/
example : (Sum.elim ![5, 5] (Sum.elim ![19, -1] ![24, 0]) : Idx → ℝ) ∉ feasibleRegion P := by
  norm_num [feasibleRegion, Sum.forall, Fin.forall_fin_two, P]

/-! ### The disease-free equilibrium and the reproduction numbers -/

/-- `s_f⁰ = 8/39` for `d_f = 2`, `θ_f = 6`, `u_f = 31`. -/
example : susceptibleFraction 2 6 31 = 8 / 39 := by
  norm_num [susceptibleFraction]

/-- `v_m⁰ = 41/55` for `d_m = 3`, `θ_m = 11`, `u_m = 41`. -/
example : vaccinatedFraction 3 11 41 = 41 / 55 := by
  norm_num [vaccinatedFraction]

/-- The effective susceptible fraction of females, `8/39 + 2/3 · 31/39 = 86/117`. -/
example : effectiveFraction 2 6 (1 / 3) 31 = 86 / 117 := by
  norm_num [effectiveFraction, susceptibleFraction, vaccinatedFraction]

/-- The effective susceptible fraction of males, `14/55 + 1/4 · 41/55 = 97/220`. -/
example : effectiveFraction 3 11 (3 / 4) 41 = 97 / 220 := by
  norm_num [effectiveFraction, susceptibleFraction, vaccinatedFraction]

/-- The disease-free equilibrium of `P` with `u_f = 31`, `u_m = 41`. -/
example : dfe P 31 41 = Sum.elim ![0, 0]
    (Sum.elim ![184 / 39, 713 / 39] ![406 / 55, 1189 / 55]) := by
  funext i
  rcases i with i | i | i <;> fin_cases i <;>
    norm_num [dfe, susceptibleFraction, vaccinatedFraction, P]

/-- `R_c(31, 41)² = 17 · 97/220 / 9 · 19 · 86/117 / 16 = 1347233/1853280`. -/
example : controlReproductionNumber P 31 41 = Real.sqrt (1347233 / 1853280) := by
  rw [controlReproductionNumber]
  norm_num [effectiveFraction, susceptibleFraction, vaccinatedFraction, P]

/-- `R₀² = 17/9 · 19/16 = 323/144`, from the definition. -/
example : basicReproductionNumber P = Real.sqrt (323 / 144) := by
  rw [basicReproductionNumber, controlReproductionNumber]
  norm_num [effectiveFraction, susceptibleFraction, vaccinatedFraction, P]

/-- `F` for `P` with `u_f = 31`, `u_m = 41`. -/
example : newInfectionMatrix P 31 41 = !![0, 37582 / 3393; 47821 / 5060, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [newInfectionMatrix, dfe, susceptibleFraction, vaccinatedFraction, P]

/-- `V = diag(9, 16)` for `P`. -/
example : transitionMatrix P = !![9, 0; 0, 16] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitionMatrix, P]

/-- `K = F V⁻¹` for `P` with `u_f = 31`, `u_m = 41`, from the definition. -/
example : nextGenerationMatrix P 31 41 = !![0, 18791 / 27144; 47821 / 45540, 0] := by
  have hinv : (transitionMatrix P)⁻¹ = !![1 / 9, 0; 0, 1 / 16] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [transitionMatrix, P, Matrix.mul_apply]
  simp only [nextGenerationMatrix, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [newInfectionMatrix, dfe, susceptibleFraction, vaccinatedFraction, P,
      Matrix.mul_apply]

/-- The uninfected block at `d = 2`, `θ = 6`, `u = 31`. -/
example : uninfectedBlock 2 6 31 = !![-33, 6; 31, -8] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [uninfectedBlock]

/-- The Jacobian of `P` with `u_f = 31`, `u_m = 41`, applied to `V6`. -/
example : jacobian P 31 41 *ᵥ V6 = Sum.elim ![17224 / 1131, -73619 / 2530]
    (Sum.elim ![-44589 / 377, 84875 / 1131] ![-395834 / 1265, 660357 / 2530]) := by
  funext i
  rcases i with i | i | i <;> fin_cases i <;>
    norm_num [jacobian, newInfectionMatrix, transitionMatrix, couplingBlock, uninfectedBlock,
      dfe, susceptibleFraction, vaccinatedFraction, P, V6, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two]

/-! ### Theorem 1 at concrete parameters -/

/-- **Vaccinated test parameters are below threshold.** `R_c(31, 41)² = 1347233/1853280 < 1` for
`P`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (5). -/
private theorem controlReproductionNumber_P_lt_one : controlReproductionNumber P 31 41 < 1 := by
  rw [controlReproductionNumber, Real.sqrt_lt' one_pos]
  norm_num [effectiveFraction, susceptibleFraction, vaccinatedFraction, P]

/-- **Unvaccinated test parameters are above threshold.** `R₀² = 323/144 > 1` for `P`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (6). -/
private theorem one_lt_controlReproductionNumber_P : 1 < controlReproductionNumber P 0 0 := by
  rw [controlReproductionNumber, Real.lt_sqrt zero_le_one]
  norm_num [effectiveFraction, susceptibleFraction, vaccinatedFraction, P]

/-- With `u_f = 31`, `u_m = 41`, the disease-free equilibrium of `P` is locally exponentially
stable. -/
example : ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Idx → ℝ, ‖x₀ - dfe P 31 41‖ < δ →
    (∃ x : ℝ → Idx → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (field P 31 41 (x t)) t) ∧
    ∀ x : ℝ → Idx → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field P 31 41 (x t)) t) → x 0 = x₀ →
      ∀ t, 0 ≤ t → ‖x t - dfe P 31 41‖ ≤ C * Real.exp (-(μ * t)) * ‖x₀ - dfe P 31 41‖ :=
  (dfe_threshold P_valid (by norm_num) (by norm_num)).1 controlReproductionNumber_P_lt_one

/-- Without vaccination, the disease-free equilibrium of `P` is unstable. -/
example : ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Idx → ℝ, ∃ T : ℝ, 0 ≤ T ∧ x 0 ∈ feasibleRegion P ∧
    ‖x 0 - dfe P 0 0‖ < δ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field P 0 0 (x t)) t) ∧
    ε ≤ ‖x T - dfe P 0 0‖ :=
  (dfe_threshold P_valid le_rfl le_rfl).2 one_lt_controlReproductionNumber_P

/-- Vaccinating both sexes of `P` lowers the reproduction number. -/
example : controlReproductionNumber P 31 41 < basicReproductionNumber P :=
  controlReproductionNumber_lt_basicReproductionNumber P_valid (by norm_num) (by norm_num)
    (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by norm_num [P])

end DomainsTest.Biology.Epidemiology.TwoSexSTIVaccination
