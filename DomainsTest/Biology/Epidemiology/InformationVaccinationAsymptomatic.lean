/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InformationVaccinationAsymptomatic

/-!
# Tests for information-dependent vaccination with asymptomatic carriers

Concrete checks of `Domains.Biology.Epidemiology.InformationVaccinationAsymptomatic`, unfolding
the definitions:

* the parameters `P` with `Λ = 10`, `μ = 2`, `β = 4`, `ε_a = 2/3`, `ε_s = 3/4`, `ρ = 5`,
  `η = 11`, `ν_a = 3`, `ν_s = 1`, `δ = 9`, `σ = 1/5`, `φ₀ = 6`, `a = 8`, `k = 5/6` and
  `φ₁(M) = M / 10`: the force of infection and the field at a state with distinct entries, the
  disease-free equilibrium `(5/4, 0, 0, 0, 15/4, 0)`, the splitting `ℱ - 𝒱`, the matrices `F`
  and `V`, `R₀ = 1625/1344`, `R_V = 325/672`, `p = 3/4`, `φ₀ᶜ = 562/1019` and `p_c = 281/1300`;
* `R_V = ρ(F V⁻¹) < 1` and the Hurwitz property of `F - V` for `P`, `R₀ = ρ(F V⁻¹)` for `P0`
  (`φ₀ = 0`), `R_V > 1` for `Q` (`σ = 19/20 ≥ 1 / R₀`) and for `P1` (`φ₀ = 1/10 < φ₀ᶜ`);
* a state with `I_s = 0` that is not an equilibrium.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.InformationVaccinationAsymptomatic

open Domains.Biology.Epidemiology.InformationVaccinationAsymptomatic
open MathlibExt.Biology.Epidemiology Matrix

/-- **Test parameters with distinct rates.** `Λ = 10`, `μ = 2`, `β = 4`, `ε_a = 2/3`,
`ε_s = 3/4`, `ρ = 5`, `η = 11`, `ν_a = 3`, `ν_s = 1`, `δ = 9`, `σ = 1/5`, `φ₀ = 6`, `a = 8`,
`k = 5/6` and `φ₁(M) = M / 10`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 2.5, Eqs. (3a)–(3f) (the model it instantiates). -/
noncomputable def P : Params where
  Λ := 10
  μ := 2
  β := 4
  εa := 2 / 3
  εs := 3 / 4
  ρ := 5
  η := 11
  νa := 3
  νs := 1
  δ := 9
  σ := 1 / 5
  φ₀ := 6
  φ₁ := fun M => M / 10
  a := 8
  k := 5 / 6

/-- **Test parameters without vaccination.** `P` with `φ₀ = 0`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 2. -/
noncomputable def P0 : Params := { P with φ₀ := 0 }

/-- **Test parameters with a poor vaccine.** `P` with `σ = 19/20`, so `σ ≥ 1 / R₀`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 5. -/
noncomputable def Q : Params := { P with σ := 19 / 20 }

/-- **Test parameters with too little vaccination.** `P` with `φ₀ = 1/10`, below the critical
rate `562/1019`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 5. -/
noncomputable def P1 : Params := { P with φ₀ := 1 / 10 }

/-- **Test state with distinct entries.** `(S, E, I_a, I_s, V, M) = (9, 2, 3, 5, 7, 6)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 2.5 (a state of model (3)). -/
def x0 : Fin 6 → ℝ := ![9, 2, 3, 5, 7, 6]

/-! ### The model -/

/-- The force of infection at `x0` is `4 (2/3 · 3 + 3/4 · 5) = 23`. -/
example : forceOfInfection P x0 = 23 := by
  norm_num [forceOfInfection, P, x0]

/-- The field at `x0`, entry by entry. -/
example : field P x0 = ![-1372 / 5, 1126 / 5, -38, -27, 66 / 5, -44 / 3] := by
  funext i
  fin_cases i <;> norm_num [field, forceOfInfection, P, x0]

private theorem dfeSusceptible_P : dfeSusceptible P = 5 / 4 := by
  norm_num [dfeSusceptible, P]

private theorem dfeVaccinated_P : dfeVaccinated P = 15 / 4 := by
  norm_num [dfeVaccinated, P]

/-- The disease-free equilibrium of `P`. -/
example : dfe P = ![5 / 4, 0, 0, 0, 15 / 4, 0] := by
  funext i
  fin_cases i <;> simp [dfe, dfeSusceptible_P, dfeVaccinated_P]

/-- The effective susceptible pool of `P` is `5/4 + 1/5 · 15/4 = 2`. -/
example : dfeSusceptible P + P.σ * dfeVaccinated P = 2 := by
  rw [dfeSusceptible_add_mul_dfeVaccinated (by norm_num [P]) (by norm_num [P])]
  norm_num [P]

/-- The disease-free state of `P` is an equilibrium. -/
example : field P (dfe P) = 0 :=
  field_dfe (by norm_num [P]) (by norm_num [P]) (by norm_num [P])

/-- A state with `I_s = 0` but `E ≠ 0` is not an equilibrium. -/
example : field P ![5 / 4, 1, 0, 0, 15 / 4, 0] ≠ 0 := by
  rw [Ne, field_eq_zero_iff_eq_dfe (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
    (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by simp)]
  intro h
  have := congrFun h 1
  simp [dfe] at this

/-! ### The next-generation matrix -/

/-- New infections at `S = 9`, `V = 7` and `(E, I_a, I_s) = (2, 3, 5)`. -/
example : newInfections P 9 7 ![2, 3, 5] = ![1196 / 5, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [newInfections, P]

/-- Transfers at `(E, I_a, I_s) = (2, 3, 5)`. -/
example : transfers P ![2, 3, 5] = ![14, 38, 27] := by
  funext i
  fin_cases i <;> norm_num [transfers, P]

/-- The infected rates of `x0` are `ℱ - 𝒱`. -/
example : ![field P x0 1, field P x0 2, field P x0 3] = ![1126 / 5, -38, -27] := by
  rw [infectedField_eq]
  funext i
  fin_cases i <;> norm_num [newInfections, transfers, P, x0]

private theorem ngmF_P : ngmF P = !![0, 16 / 3, 6; 0, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ngmF, dfeSusceptible_P, dfeVaccinated_P] <;>
    norm_num [P]

private theorem ngmV_P : ngmV P = !![7, 0, 0; -5, 16, 0; 0, -11, 12] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ngmV, P]

/-- The entries of `F` and `V` for `P`. -/
example : ngmF P 0 1 = 16 / 3 ∧ ngmF P 0 2 = 6 ∧ ngmV P 0 0 = 7 ∧ ngmV P 1 0 = -5 ∧
    ngmV P 1 1 = 16 ∧ ngmV P 2 1 = -11 ∧ ngmV P 2 2 = 12 := by
  rw [ngmF_P, ngmV_P]
  norm_num

/-! ### Reproduction numbers -/

private theorem basicReproductionNumber_P : basicReproductionNumber P = 1625 / 1344 := by
  norm_num [basicReproductionNumber, P]

private theorem controlReproductionNumber_P : controlReproductionNumber P = 325 / 672 := by
  rw [controlReproductionNumber, basicReproductionNumber_P]
  norm_num [P]

/-- `R₀` and `R_V` of `P`. -/
example : basicReproductionNumber P = 1625 / 1344 ∧ controlReproductionNumber P = 325 / 672 :=
  ⟨basicReproductionNumber_P, controlReproductionNumber_P⟩

/-- The vaccinated fraction of `P` is `(15/4) / (5/4 + 15/4) = 3/4`. -/
example : vaccinatedFraction P = 3 / 4 := by
  rw [vaccinatedFraction, dfeSusceptible_P, dfeVaccinated_P]
  norm_num

/-- The critical vaccination rate of `P` is
`2 (1625/1344 - 1) / (1 - 1/5 · 1625/1344) = 562/1019`. -/
example : criticalVaccinationRate P = 562 / 1019 := by
  rw [criticalVaccinationRate, basicReproductionNumber_P]
  norm_num [P]

/-- `R_V = ρ(F V⁻¹) = 325/672` for `P`. -/
example : NextGenerationMatrix.R0 (ngmF P) (ngmV P) = 325 / 672 := by
  rw [R0_ngmF_ngmV (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
    (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
    (by norm_num [P]) (by norm_num [P]) (by norm_num [P]), controlReproductionNumber_P]

/-- Without vaccination, `ρ(F V⁻¹) = R₀ = 1625/1344`. -/
example : NextGenerationMatrix.R0 (ngmF P0) (ngmV P0) = 1625 / 1344 := by
  rw [R0_ngmF_ngmV_of_rate_eq_zero rfl (by norm_num [P0, P]) (by norm_num [P0, P])
    (by norm_num [P0, P]) (by norm_num [P0, P]) (by norm_num [P0, P]) (by norm_num [P0, P])
    (by norm_num [P0, P]) (by norm_num [P0, P]) (by norm_num [P0, P]) (by norm_num [P0, P])
    (by norm_num [P0, P])]
  norm_num [basicReproductionNumber, P0, P]

/-- `R_V = R₀ (1 - (1 - σ) p)` for `P`, as the leaky-vaccine number `Rv R₀ 1 (4/5) (3/4)`. -/
example : controlReproductionNumber P =
    SISVaccination.Rv (1625 / 1344) 1 (1 - 1 / 5) (3 / 4) := by
  rw [controlReproductionNumber_eq_Rv (by norm_num [P]) (by norm_num [P]) (by norm_num [P]),
    basicReproductionNumber_P, vaccinatedFraction_eq (by norm_num [P]) (by norm_num [P])
      (by norm_num [P])]
  norm_num [P]

/-- `R_V < R₀` for `P`. -/
example : controlReproductionNumber P < basicReproductionNumber P :=
  controlReproductionNumber_lt (by rw [basicReproductionNumber_P]; norm_num) (by norm_num [P])
    (by norm_num [P]) (by norm_num [P])

/-- `R_V = R₀` without vaccination. -/
example : controlReproductionNumber P0 = basicReproductionNumber P0 :=
  (controlReproductionNumber_eq_iff (by norm_num [basicReproductionNumber, P0, P])
    (by norm_num [P0, P]) (by norm_num [P0, P])).2 (Or.inl rfl)

/-! ### Critical vaccination -/

/-- `P` has `σ = 1/5 < 1 / R₀` and `φ₀ = 6 > φ₀ᶜ = 562/1019`, so `R_V < 1`. -/
example : controlReproductionNumber P < 1 := by
  refine (controlReproductionNumber_lt_one_iff (by rw [basicReproductionNumber_P]; norm_num)
    (by rw [basicReproductionNumber_P]; norm_num [P]) (by norm_num [P]) (by norm_num [P])).2 ?_
  rw [criticalVaccinationRate, basicReproductionNumber_P]
  norm_num [P]

/-- `Q` has `σ = 19/20 ≥ 1 / R₀`, so `R₀ > 1` and `R_V > 1`. -/
example : 1 < basicReproductionNumber Q ∧ 1 < controlReproductionNumber Q := by
  have hR : basicReproductionNumber Q = 1625 / 1344 := by
    norm_num [basicReproductionNumber, Q, P]
  exact one_lt_of_inv_basicReproductionNumber_le (by rw [hR]; norm_num) (by norm_num [Q, P])
    (by rw [hR]; norm_num [Q, P]) (by norm_num [Q, P]) (by norm_num [Q, P])

/-- `P1` has `0 ≤ φ₀ = 1/10 < φ₀ᶜ = 562/1019`, so `R_V > 1`. -/
example : 1 < controlReproductionNumber P1 := by
  have hR : basicReproductionNumber P1 = 1625 / 1344 := by
    norm_num [basicReproductionNumber, P1, P]
  refine one_lt_controlReproductionNumber_of_lt_criticalVaccinationRate
    (by rw [hR]; norm_num) (by norm_num [P1, P]) (by norm_num [P1, P]) (by norm_num [P1, P]) ?_
  rw [criticalVaccinationRate, hR]
  norm_num [P1, P]

/-- The critical vaccinated fraction of `P` is `(1 - 1344/1625) / (4/5) = 281/1300 < 3/4 = p`. -/
example : SISVaccination.criticalCoverage (basicReproductionNumber P) 1 (1 - P.σ) = 281 / 1300 ∧
    controlReproductionNumber P < 1 := by
  refine ⟨?_, ?_⟩
  · rw [basicReproductionNumber_P, SISVaccination.criticalCoverage]
    norm_num [P]
  · rw [controlReproductionNumber_lt_one_iff_criticalCoverage_lt
      (by rw [basicReproductionNumber_P]; norm_num) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P]), basicReproductionNumber_P,
      vaccinatedFraction_eq (by norm_num [P]) (by norm_num [P]) (by norm_num [P]),
      SISVaccination.criticalCoverage]
    norm_num [P]

/-! ### Linearized threshold -/

/-- `F - V` is Hurwitz for `P`, since `R_V = 325/672 < 1`. -/
example : (ngmF P - ngmV P).IsHurwitz := by
  rw [isHurwitz_iff (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
    (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
    (by norm_num [P]) (by norm_num [P]) (by norm_num [P]), controlReproductionNumber_P]
  norm_num

/-- `F - V` has an eigenvalue with positive real part for `P1`, since `R_V > 1`. -/
example : ∃ z ∈ spectrum ℂ ((ngmF P1 - ngmV P1).map (algebraMap ℝ ℂ)), 0 < z.re := by
  rw [exists_re_pos_iff (by norm_num [P1, P]) (by norm_num [P1, P]) (by norm_num [P1, P])
    (by norm_num [P1, P]) (by norm_num [P1, P]) (by norm_num [P1, P]) (by norm_num [P1, P])
    (by norm_num [P1, P]) (by norm_num [P1, P]) (by norm_num [P1, P]) (by norm_num [P1, P])
    (by norm_num [P1, P])]
  norm_num [controlReproductionNumber, basicReproductionNumber, P1, P]

end DomainsTest.Biology.Epidemiology.InformationVaccinationAsymptomatic
