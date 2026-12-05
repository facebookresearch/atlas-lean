/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRWSImmunityPartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Tests for the SIRWS model with an asymmetric immunity partition, computed from the definitions.

`stableParams` (`β = 6`, `γ = 1`, `μ = κ = ν = 1/2`, `α = 3`, so `ω = 3/2`) has `R₀ = 4`,
`(c₁ ν + c₂)² + c₃ ν = (57/8)²` and the endemic equilibrium `(1/4, 1/3, 1/4)`; there
`a₁ = 25/4`, `a₂ = 27/2`, `a₃ = 57/4` and `y = 561/8 > 0`, so it is linearly stable. With `α = 3/2`
instead (`swappedParams`, `ω = 3`) the endemic equilibrium is `(1/4, 1/3, 1/3)`: the same `S*` and
`I*`, another `R*`, and the same characteristic polynomial. `unstableParams` (`β = 150`, `γ = 12`,
`μ = 1/80`, `κ = 1/10`, `ν = 3`, `α = 3`) has `y = -60746283/152529920 < 0`, so its endemic
equilibrium is linearly unstable. `hopfParams` (`β = 200`, `γ = 133`, `μ = 1/4`, `κ = 1/2`,
`ν = 8`, `α = 3`) has the endemic equilibrium `(533/800, 1/800, 133/600)` with `a₁ = 5`,
`a₂ = 587/16`, `a₃ = 2935/16` and `y = 0`, so its eigenvalues are `-5` and `±i √(587/16)`.
`pertussisParams` takes the source's pertussis values (13), with `α = 2` and `ν = 1`, and
`lowParams` has `R₀ = 2/3`. -/

open Filter Polynomial
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.SIRWSImmunityPartition

open Domains.Biology.Epidemiology.SIRWSImmunityPartition

/-! ### A linearly stable endemic equilibrium -/

/-- Admissible parameters with a linearly stable endemic equilibrium (see the module docstring). -/
noncomputable def stableParams : Params where
  β := 6
  γ := 1
  μ := 1 / 2
  κ := 1 / 2
  α := 3
  ν := 1 / 2

/-- `stableParams` is admissible: the hypotheses of `Params.Admissible` are satisfiable. -/
lemma stableParams_admissible : stableParams.Admissible := by
  constructor <;> norm_num [stableParams]

lemma omega_stableParams : omega stableParams = 3 / 2 := by norm_num [omega, stableParams]

lemma R0_stableParams : R0 stableParams = 4 := by norm_num [R0, stableParams]

lemma one_lt_R0_stableParams : 1 < R0 stableParams := by rw [R0_stableParams]; norm_num

/-- The discriminant of the endemic quadratic of `stableParams` is `(57/8)²`. -/
lemma disc_stableParams :
    (c₁ stableParams * stableParams.ν + c₂ stableParams) ^ 2 + c₃ stableParams * stableParams.ν =
      (57 / 8) ^ 2 := by
  norm_num [c₁, c₂, c₃, omega, stableParams]

lemma endemicInfected_stableParams : endemicInfected stableParams = 1 / 3 := by
  rw [endemicInfected, disc_stableParams, Real.sqrt_sq (by norm_num)]
  norm_num [c₁, c₂, omega, stableParams]

/-- The endemic equilibrium of `stableParams` is `(1/4, 1/3, 1/4)`. -/
lemma endemicEquilibrium_stableParams :
    endemicEquilibrium stableParams = ![1 / 4, 1 / 3, 1 / 4] := by
  funext i
  fin_cases i <;> simp [endemicEquilibrium, endemicInfected_stableParams, omega_stableParams] <;>
    norm_num [stableParams]

/-- It is an equilibrium, by direct computation. -/
lemma vectorField_stableParams : vectorField stableParams ![1 / 4, 1 / 3, 1 / 4] = 0 := by
  funext i
  fin_cases i <;> norm_num [vectorField, omega, stableParams]

/-- The coefficients of its characteristic polynomial: `a₁ = 25/4`, `a₂ = 27/2`, `a₃ = 57/4`. -/
lemma charCoeff_stableParams :
    charCoeff₁ stableParams = 25 / 4 ∧ charCoeff₂ stableParams = 27 / 2 ∧
      charCoeff₃ stableParams = 57 / 4 := by
  have hW : endemicWaning stableParams = 1 / 6 := by
    rw [endemicWaning, endemicEquilibrium_stableParams]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [charCoeff₁, endemicInfected_stableParams, omega_stableParams]
    norm_num [stableParams]
  · rw [charCoeff₂, endemicInfected_stableParams, omega_stableParams]
    norm_num [stableParams]
  · rw [charCoeff₃, endemicInfected_stableParams, omega_stableParams, hW]
    norm_num [stableParams]

/-- The characteristic polynomial at the endemic equilibrium is
`λ³ + 25/4 λ² + 27/2 λ + 57/4`. -/
lemma charpoly_stableParams :
    (linearization stableParams (endemicEquilibrium stableParams)).charpoly =
      X ^ 3 + C (25 / 4) * X ^ 2 + C (27 / 2) * X + C (57 / 4) := by
  obtain ⟨h1, h2, h3⟩ := charCoeff_stableParams
  rw [charpoly_linearization_endemicEquilibrium stableParams_admissible, h1, h2, h3]

/-- `y = a₁ a₂ - a₃ = 561/8`. -/
lemma stabilityFunction_stableParams : stabilityFunction stableParams = 561 / 8 := by
  obtain ⟨h1, h2, h3⟩ := charCoeff_stableParams
  rw [stabilityFunction_eq stableParams_admissible, h1, h2, h3]
  norm_num

/-- By the Routh–Hurwitz clause, `y > 0` makes the endemic equilibrium linearly stable. -/
lemma isLinearlyStable_stableParams :
    IsLinearlyStable stableParams (endemicEquilibrium stableParams) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    equilibria_and_routhHurwitz_stability stableParams stableParams_admissible
  obtain ⟨-, -, -, -, -, hiff, -⟩ := h one_lt_R0_stableParams
  exact hiff.2 (by rw [stabilityFunction_stableParams]; norm_num)

/-- Global forward solutions starting near it decay to it exponentially. -/
example : ∃ δ K a : ℝ, 0 < δ ∧ 0 < K ∧ 0 < a ∧ ∀ y : ℝ → Fin 3 → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt y (vectorField stableParams (y t)) t) →
      ‖y 0 - endemicEquilibrium stableParams‖ < δ → ∀ t, 0 ≤ t →
        ‖y t - endemicEquilibrium stableParams‖ ≤
          K * Real.exp (-(a * t)) * ‖y 0 - endemicEquilibrium stableParams‖ :=
  isLinearlyStable_stableParams.exists_decay
    (by rw [endemicEquilibrium_stableParams]; exact vectorField_stableParams)

/-- For `R₀ = 4 > 1` the disease-free equilibrium is linearly unstable. -/
example : IsLinearlyUnstable stableParams ![1, 0, 0] := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ :=
    equilibria_and_routhHurwitz_stability stableParams stableParams_admissible
  exact h one_lt_R0_stableParams

/-- The feasible equilibria of `stableParams` are `(1, 0, 0)` and `(1/4, 1/3, 1/4)`. -/
example (x : Fin 3 → ℝ) (hx : vectorField stableParams x = 0) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1)
    (h2 : 0 ≤ x 2) (hs : x 0 + x 1 + x 2 ≤ 1) : x = ![1, 0, 0] ∨ x = ![1 / 4, 1 / 3, 1 / 4] := by
  obtain ⟨-, -, -, -, h, -⟩ :=
    equilibria_and_routhHurwitz_stability stableParams stableParams_admissible
  rw [← endemicEquilibrium_stableParams]
  exact (h one_lt_R0_stableParams).2.2.2.2.2.2.2 x hx h0 h1 h2 hs

/-! ### Swapping the full and waning immunity periods -/

/-- `stableParams` with `α = 3/2`, so that `ω = 3`: the two periods of `stableParams` swapped. -/
noncomputable def swappedParams : Params := { stableParams with α := 3 / 2 }

lemma swappedParams_admissible : swappedParams.Admissible := by
  constructor <;> norm_num [swappedParams, stableParams]

lemma omega_swappedParams : omega swappedParams = 3 := by
  norm_num [omega, swappedParams]

lemma endemicInfected_swappedParams : endemicInfected swappedParams = 1 / 3 := by
  have hD : (c₁ swappedParams * swappedParams.ν + c₂ swappedParams) ^ 2 +
      c₃ swappedParams * swappedParams.ν = (57 / 8) ^ 2 := by
    norm_num [c₁, c₂, c₃, omega, swappedParams, stableParams]
  rw [endemicInfected, hD, Real.sqrt_sq (by norm_num)]
  norm_num [c₁, c₂, omega, swappedParams, stableParams]

/-- The endemic equilibrium of `swappedParams` is `(1/4, 1/3, 1/3)`: the same `S*` and `I*` as for
`stableParams`, and another `R*`. -/
lemma endemicEquilibrium_swappedParams :
    endemicEquilibrium swappedParams = ![1 / 4, 1 / 3, 1 / 3] := by
  funext i
  fin_cases i <;> simp [endemicEquilibrium, endemicInfected_swappedParams, omega_swappedParams] <;>
    norm_num [swappedParams, stableParams]

/-- The partition clause at `α = 3`: the swapped partition has the same characteristic polynomial,
here `λ³ + 25/4 λ² + 27/2 λ + 57/4`. -/
lemma charpoly_swappedParams :
    (linearization swappedParams (endemicEquilibrium swappedParams)).charpoly =
      X ^ 3 + C (25 / 4) * X ^ 2 + C (27 / 2) * X + C (57 / 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    equilibria_and_routhHurwitz_stability stableParams stableParams_admissible
  have hc := (h 3 (by norm_num)).2.1
  rw [show (3 : ℝ) / (3 - 1) = 3 / 2 by norm_num] at hc
  exact hc.trans charpoly_stableParams

/-- The same polynomial, computed from the coefficients `a₁, a₂, a₃` of `swappedParams`. -/
example : (linearization swappedParams (endemicEquilibrium swappedParams)).charpoly =
    X ^ 3 + C (25 / 4) * X ^ 2 + C (27 / 2) * X + C (57 / 4) := by
  have hW : endemicWaning swappedParams = 1 / 12 := by
    rw [endemicWaning, endemicEquilibrium_swappedParams]
    norm_num
  have h1 : charCoeff₁ swappedParams = 25 / 4 := by
    rw [charCoeff₁, endemicInfected_swappedParams, omega_swappedParams]
    norm_num [swappedParams, stableParams]
  have h2 : charCoeff₂ swappedParams = 27 / 2 := by
    rw [charCoeff₂, endemicInfected_swappedParams, omega_swappedParams]
    norm_num [swappedParams, stableParams]
  have h3 : charCoeff₃ swappedParams = 57 / 4 := by
    rw [charCoeff₃, endemicInfected_swappedParams, omega_swappedParams, hW]
    norm_num [swappedParams, stableParams]
  rw [charpoly_linearization_endemicEquilibrium swappedParams_admissible, h1, h2, h3]

/-! ### A linearly unstable endemic equilibrium -/

/-- Admissible parameters with `y < 0` at the endemic equilibrium (see the module docstring). -/
noncomputable def unstableParams : Params where
  β := 150
  γ := 12
  μ := 1 / 80
  κ := 1 / 10
  α := 3
  ν := 3

lemma unstableParams_admissible : unstableParams.Admissible := by
  constructor <;> norm_num [unstableParams]

lemma one_lt_R0_unstableParams : 1 < R0 unstableParams := by
  norm_num [R0, unstableParams]

lemma endemicInfected_unstableParams : endemicInfected unstableParams = 1079 / 372000 := by
  have hD : (c₁ unstableParams * unstableParams.ν + c₂ unstableParams) ^ 2 +
      c₃ unstableParams * unstableParams.ν = (101711 / 3200) ^ 2 := by
    norm_num [c₁, c₂, c₃, omega, unstableParams]
  rw [endemicInfected, hD, Real.sqrt_sq (by norm_num)]
  norm_num [c₁, c₂, omega, unstableParams]

/-- The endemic equilibrium of `unstableParams` is `(961/12000, 1079/372000, 7553/9920)`. -/
lemma endemicEquilibrium_unstableParams :
    endemicEquilibrium unstableParams = ![961 / 12000, 1079 / 372000, 7553 / 9920] := by
  funext i
  fin_cases i <;> simp [endemicEquilibrium, endemicInfected_unstableParams] <;>
    norm_num [omega, unstableParams]

/-- It is an equilibrium, by direct computation. -/
example : vectorField unstableParams ![961 / 12000, 1079 / 372000, 7553 / 9920] = 0 := by
  funext i
  fin_cases i <;> norm_num [vectorField, omega, unstableParams]

/-- `y = -60746283/152529920 < 0`. -/
lemma stabilityFunction_unstableParams :
    stabilityFunction unstableParams = -60746283 / 152529920 := by
  have hW : endemicWaning unstableParams = 249 / 1600 := by
    rw [endemicWaning, endemicEquilibrium_unstableParams]
    norm_num
  rw [stabilityFunction_eq unstableParams_admissible, charCoeff₁, charCoeff₂, charCoeff₃,
    endemicInfected_unstableParams, hW]
  norm_num [omega, unstableParams]

/-- By the Routh–Hurwitz clause, `y < 0` makes the endemic equilibrium linearly unstable. -/
example : IsLinearlyUnstable unstableParams (endemicEquilibrium unstableParams) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    equilibria_and_routhHurwitz_stability unstableParams unstableParams_admissible
  obtain ⟨-, -, -, -, -, -, hneg, -⟩ := h one_lt_R0_unstableParams
  exact hneg (by rw [stabilityFunction_unstableParams]; norm_num)

/-! ### A zero of the Routh–Hurwitz function -/

/-- Admissible parameters with `y = 0` at the endemic equilibrium (see the module docstring). -/
noncomputable def hopfParams : Params where
  β := 200
  γ := 133
  μ := 1 / 4
  κ := 1 / 2
  α := 3
  ν := 8

lemma hopfParams_admissible : hopfParams.Admissible := by
  constructor <;> norm_num [hopfParams]

lemma one_lt_R0_hopfParams : 1 < R0 hopfParams := by
  norm_num [R0, hopfParams]

lemma endemicInfected_hopfParams : endemicInfected hopfParams = 1 / 800 := by
  have hD : (c₁ hopfParams * hopfParams.ν + c₂ hopfParams) ^ 2 +
      c₃ hopfParams * hopfParams.ν = (2935 / 4) ^ 2 := by
    norm_num [c₁, c₂, c₃, omega, hopfParams]
  rw [endemicInfected, hD, Real.sqrt_sq (by norm_num)]
  norm_num [c₁, c₂, omega, hopfParams]

/-- The endemic equilibrium of `hopfParams` is `(533/800, 1/800, 133/600)`. -/
lemma endemicEquilibrium_hopfParams :
    endemicEquilibrium hopfParams = ![533 / 800, 1 / 800, 133 / 600] := by
  funext i
  fin_cases i <;> simp [endemicEquilibrium, endemicInfected_hopfParams] <;>
    norm_num [omega, hopfParams]

/-- It is an equilibrium, by direct computation. -/
example : vectorField hopfParams ![533 / 800, 1 / 800, 133 / 600] = 0 := by
  funext i
  fin_cases i <;> norm_num [vectorField, omega, hopfParams]

/-- The characteristic polynomial at the endemic equilibrium is `λ³ + 5 λ² + 587/16 λ + 2935/16`,
and `5 · 587/16 = 2935/16`. -/
lemma charpoly_hopfParams :
    (linearization hopfParams (endemicEquilibrium hopfParams)).charpoly =
      X ^ 3 + C 5 * X ^ 2 + C (587 / 16) * X + C (2935 / 16) := by
  have hW : endemicWaning hopfParams = 133 / 1200 := by
    rw [endemicWaning, endemicEquilibrium_hopfParams]
    norm_num
  have h1 : charCoeff₁ hopfParams = 5 := by
    rw [charCoeff₁, endemicInfected_hopfParams]
    norm_num [omega, hopfParams]
  have h2 : charCoeff₂ hopfParams = 587 / 16 := by
    rw [charCoeff₂, endemicInfected_hopfParams]
    norm_num [omega, hopfParams]
  have h3 : charCoeff₃ hopfParams = 2935 / 16 := by
    rw [charCoeff₃, endemicInfected_hopfParams, hW]
    norm_num [omega, hopfParams]
  rw [charpoly_linearization_endemicEquilibrium hopfParams_admissible, h1, h2, h3]

lemma coeff_charpoly_hopfParams :
    (linearization hopfParams (endemicEquilibrium hopfParams)).charpoly.coeff 2 = 5 ∧
      (linearization hopfParams (endemicEquilibrium hopfParams)).charpoly.coeff 1 = 587 / 16 ∧
      (linearization hopfParams (endemicEquilibrium hopfParams)).charpoly.coeff 0 = 2935 / 16 := by
  rw [charpoly_hopfParams]
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_C, coeff_X_pow]

/-- `y = 5 · 587/16 - 2935/16 = 0`. -/
lemma stabilityFunction_hopfParams : stabilityFunction hopfParams = 0 := by
  obtain ⟨h2, h1, h0⟩ := coeff_charpoly_hopfParams
  rw [stabilityFunction, h2, h1, h0]
  norm_num

/-- By the Routh–Hurwitz clause at `y = 0`, the eigenvalues at the endemic equilibrium are `-5`,
`i √(587/16)` and `-i √(587/16)`, and `i √(587/16)` is a simple root of the characteristic
polynomial. -/
example : (∀ z : ℂ, z ∈ spectrum ℂ ((linearization hopfParams
      (endemicEquilibrium hopfParams)).map (algebraMap ℝ ℂ)) ↔
      z = -5 ∨ z = (√(587 / 16) : ℂ) * Complex.I ∨ z = -((√(587 / 16) : ℂ) * Complex.I)) ∧
    ((linearization hopfParams (endemicEquilibrium hopfParams)).charpoly.map
      (algebraMap ℝ ℂ)).rootMultiplicity ((√(587 / 16) : ℂ) * Complex.I) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    equilibria_and_routhHurwitz_stability hopfParams hopfParams_admissible
  obtain ⟨-, -, -, -, -, -, -, h0⟩ := h one_lt_R0_hopfParams
  obtain ⟨hroots, hmult⟩ := h0 stabilityFunction_hopfParams
  obtain ⟨hc2, hc1, -⟩ := coeff_charpoly_hopfParams
  simp only [hc2, hc1] at hroots hmult
  refine ⟨fun z => ?_, hmult⟩
  rw [hroots z]
  norm_num

/-! ### The source's pertussis parameters -/

/-- The source's pertussis values (13), `γ = 17`, `κ = 1/10`, `μ = 1/80` and `β = 260`, with the
symmetric partition `α = 2` and `ν = 1`. -/
noncomputable def pertussisParams : Params where
  β := 260
  γ := 17
  μ := 1 / 80
  κ := 1 / 10
  α := 2
  ν := 1

lemma pertussisParams_admissible : pertussisParams.Admissible := by
  constructor <;> norm_num [pertussisParams]

/-- `R₀ = 20800/1361`, about `15.28` as in the source. -/
lemma R0_pertussisParams : R0 pertussisParams = 20800 / 1361 := by
  norm_num [R0, pertussisParams]

/-- The symmetric partition: `ω = α = 2`, and `η = κ (α + ω) = 4 κ`. -/
example : omega pertussisParams = 2 ∧
    pertussisParams.κ * (pertussisParams.α + omega pertussisParams) = 4 * pertussisParams.κ := by
  norm_num [omega, pertussisParams]

/-- The endemic equilibrium is positive (`S*, I*, R* > 0` and `S* + I* + R* < 1`), and `α = 2` is
a strict local extremum of `y`. -/
example : 0 < endemicEquilibrium pertussisParams 0 ∧ 0 < endemicEquilibrium pertussisParams 1 ∧
    0 < endemicEquilibrium pertussisParams 2 ∧
    endemicEquilibrium pertussisParams 0 + endemicEquilibrium pertussisParams 1 +
      endemicEquilibrium pertussisParams 2 < 1 ∧
    IsLocalExtr (fun a => stabilityFunction { pertussisParams with α := a }) 2 ∧
    ∀ᶠ a in 𝓝[≠] (2 : ℝ), stabilityFunction { pertussisParams with α := a } ≠
      stabilityFunction { pertussisParams with α := 2 } := by
  obtain ⟨-, -, -, -, h5, -, -, -, -, -, -, -, -, -, -, -, -, h18⟩ :=
    equilibria_and_routhHurwitz_stability pertussisParams pertussisParams_admissible
  have hR0 : 1 < R0 pertussisParams := by rw [R0_pertussisParams]; norm_num
  obtain ⟨-, -, -, h0, h1, h2, hs, -⟩ := h5 hR0
  exact ⟨h0, h1, h2, hs, h18 hR0⟩

/-! ### Below the threshold -/

/-- Admissible parameters with `R₀ = 2/3`. -/
noncomputable def lowParams : Params where
  β := 1
  γ := 1
  μ := 1 / 2
  κ := 1 / 2
  α := 2
  ν := 1

lemma lowParams_admissible : lowParams.Admissible := by
  constructor <;> norm_num [lowParams]

lemma R0_lowParams : R0 lowParams = 2 / 3 := by norm_num [R0, lowParams]

/-- For `R₀ < 1` the disease-free equilibrium is linearly stable, and it is the only feasible
equilibrium. -/
example : IsLinearlyStable lowParams ![1, 0, 0] ∧
    ∀ x : Fin 3 → ℝ, vectorField lowParams x = 0 → 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      x 0 + x 1 + x 2 ≤ 1 → x = ![1, 0, 0] := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ :=
    equilibria_and_routhHurwitz_stability lowParams lowParams_admissible
  rw [R0_lowParams] at h4 h6
  exact ⟨h6 (by norm_num), h4 (by norm_num)⟩

end DomainsTest.Biology.Epidemiology.SIRWSImmunityPartition
