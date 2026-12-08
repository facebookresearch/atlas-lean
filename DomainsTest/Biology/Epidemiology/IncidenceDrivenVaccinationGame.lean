/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.IncidenceDrivenVaccinationGame
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the incidence-driven vaccination game

Direct evaluations of the definitions of
`Domains.Biology.Epidemiology.IncidenceDrivenVaccinationGame` at parameter sets with distinct,
non-unit values: `PB = (μ, β, ν, k, δ, θ, γ) = (2, 4, 1/2, 3, 1/8, 1/4, 1/16)` (so `𝓡₀ = 8/5`,
`p_c = 3/8`, `γ_c = 3/32`, `p* = 1/3`, `I* = 1/30`), `PC` with `β = 6`, `δ = 1/4`, `θ = 3/4`,
`γ = 3/64` (so `p⁰ = 3/8`), `PA` with `θ = 3/4`, `δ = 1/4`, `γ = 0` (so `W = 12129/5000`), `PG` with
`ν = 1/3`, `γ = 1/18` (so `q₃ = 1/2 ≠ p* = 1/3` and `W = 1991/441`), and three parameter sets around
the push threshold `γ̄ = 7/8` for the linear stability of `E^P`, checked from the roots of the
characteristic polynomial.
-/

@[expose] public noncomputable section

namespace DomainsTest.Biology.Epidemiology.IncidenceDrivenVaccinationGame

open Domains.Biology.Epidemiology.IncidenceDrivenVaccinationGame
open MathlibExt.Biology.Dynamics.Repressilator (linCharpoly)
open Polynomial Filter

/-- **Characteristic polynomial of the linearization as that of the Jacobian matrix.** For all
parameters `P` and states `x`, `linCharpoly (vectorField P) x` is the characteristic polynomial of
`jacobian P x`, mapped to `ℂ`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of
Theorem 2 (the Jacobian matrix of system (6)); test helper. -/
theorem linCharpoly_eq_charpoly (P : Params) (x : Fin 3 → ℝ) :
    linCharpoly (vectorField P) x = (jacobian P x).charpoly.map Complex.ofRealHom := by
  have hπ : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have hd : HasFDerivAt (vectorField P)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian P x))) x := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · have h := ((((hπ 2).const_sub 1).const_mul P.μ).fun_sub ((hπ 0).const_mul P.μ)).fun_sub
        (((hπ 0).const_mul P.β).fun_mul (hπ 1))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
      · simp [vectorField]
      · ext v
        simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        ring
    · have h := (((hπ 0).const_mul P.β).fun_mul (hπ 1)).fun_sub ((hπ 1).const_mul (P.ν + P.μ))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
      · simp [vectorField]
      · ext v
        simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        ring
    · have h := ((((hπ 2).fun_mul ((hπ 2).const_sub 1)).fun_mul
        (((((hπ 0).const_mul (P.θ * P.β)).fun_mul (hπ 1)).const_add P.δ).fun_sub
          (hπ 2))).fun_add (((hπ 2).const_sub 1).const_mul P.γ)).const_mul P.k
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
      · simp [vectorField]
      · ext v
        simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        ring
  rw [linCharpoly, hd.fderiv, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']

private def PB : Params := ⟨2, 4, 1 / 2, 3, 1 / 8, 1 / 4, 1 / 16⟩
private def PC : Params := ⟨2, 6, 1 / 2, 3, 1 / 4, 3 / 4, 3 / 64⟩
private def PA : Params := ⟨2, 4, 1 / 2, 3, 1 / 4, 3 / 4, 0⟩
private def PG : Params := ⟨2, 4, 1 / 3, 3, 1 / 8, 1 / 4, 1 / 18⟩
private def xs : Fin 3 → ℝ := ![1 / 2, 1 / 5, 1 / 4]

/-! ### Parameters and the vector field -/

example : PB.Admissible := ⟨by norm_num [PB], by norm_num [PB], by norm_num [PB], by norm_num [PB],
  by norm_num [PB], by norm_num [PB], by norm_num [PB]⟩

-- The boundary values `ν = δ = γ = 0` are admissible.
example : ({ PB with ν := 0, δ := 0, γ := 0 } : Params).Admissible :=
  ⟨by norm_num [PB], by norm_num [PB], le_refl _, by norm_num [PB], le_refl _, by norm_num [PB],
    le_refl _⟩

example : ¬ ({ PB with μ := 0 } : Params).Admissible := fun h => by
  have := h.μ_pos; norm_num at this

example : ¬ ({ PB with β := 0 } : Params).Admissible := fun h => by
  have := h.β_pos; norm_num at this

example : ¬ ({ PB with ν := -1 } : Params).Admissible := fun h => by
  have := h.ν_nonneg; norm_num at this

example : ¬ ({ PB with k := 0 } : Params).Admissible := fun h => by
  have := h.k_pos; norm_num at this

example : ¬ ({ PB with δ := -1 / 8 } : Params).Admissible := fun h => by
  have := h.δ_nonneg; norm_num at this

example : ¬ ({ PB with θ := 0 } : Params).Admissible := fun h => by
  have := h.θ_pos; norm_num at this

example : ¬ ({ PB with γ := -1 } : Params).Admissible := fun h => by
  have := h.γ_nonneg; norm_num at this

example : vectorField PB xs = ![1 / 10, -1 / 10, 81 / 640] := by
  funext i
  fin_cases i <;> norm_num [vectorField, PB, xs]

example : vectorField PB xs ≠ 0 := fun h => by
  have := congrFun h 2
  norm_num [vectorField, PB, xs] at this

/-! ### Thresholds -/

example : R0 PB = 8 / 5 := by norm_num [R0, PB]

example : criticalCoverage PB = 3 / 8 := by norm_num [criticalCoverage, R0, PB]

example : pushThreshold PB = 7 / 8 := by norm_num [pushThreshold, PB]

example : criticalPush PB = 3 / 32 := by norm_num [criticalPush, criticalCoverage, R0, PB]

example : diseaseFreeUptake PC = 3 / 8 := by
  have h : PC.δ ^ 2 + 4 * PC.γ = (1 / 2) ^ 2 := by norm_num [PC]
  unfold diseaseFreeUptake
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num [PC]

-- `PB` has `p* = 1/3`: the discriminant is `(5/16)² + 4 (1/16) (3/2) = (11/16)²`.
private lemma endemicUptake_PB : endemicUptake PB = 1 / 3 := by
  have h : (PB.δ + PB.θ * PB.μ * criticalCoverage PB) ^ 2 + 4 * PB.γ * (1 + PB.θ * PB.μ) =
      (11 / 16) ^ 2 := by norm_num [PB, criticalCoverage, R0]
  unfold endemicUptake
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num [PB, criticalCoverage, R0]

example : endemicUptake PB = 1 / 3 := endemicUptake_PB

example : endemicUptake PB ≠ criticalCoverage PB := by
  rw [endemicUptake_PB]; norm_num [criticalCoverage, R0, PB]

/-! ### Equilibria -/

example : vaccinatedEquilibrium = ![0, 0, 1] := rfl

example : diseaseFreeEquilibrium PC = ![5 / 8, 0, 3 / 8] := by
  have h : PC.δ ^ 2 + 4 * PC.γ = (1 / 2) ^ 2 := by norm_num [PC]
  funext i
  fin_cases i <;>
    simp [diseaseFreeEquilibrium, diseaseFreeUptake, h, Real.sqrt_sq] <;> norm_num [PC]

private lemma endemic_PB : endemicEquilibrium PB = ![5 / 8, 1 / 30, 1 / 3] := by
  funext i
  fin_cases i
  · norm_num [endemicEquilibrium, R0, PB]
  · simp only [endemicEquilibrium, endemicUptake_PB]
    norm_num [criticalCoverage, R0, PB]
  · simp [endemicEquilibrium, endemicUptake_PB]

example : endemicEquilibrium PB = ![5 / 8, 1 / 30, 1 / 3] := endemic_PB

example : vectorField PB (endemicEquilibrium PB) = 0 := by
  rw [endemic_PB]
  funext i
  fin_cases i <;> norm_num [vectorField, PB]

/-! ### The quantities of Theorem 2 -/

private lemma I_PB : endemicEquilibrium PB 1 = 1 / 30 := by rw [endemic_PB]; rfl

private lemma q1_PB : q1 PB = 32 / 15 := by
  rw [q1, I_PB]; norm_num [PB]

private lemma q2_PB : q2 PB = 1 / 3 := by
  rw [q2, I_PB]; norm_num [PB]

private lemma q3_PB : q3 PB = 25 / 48 := by
  rw [q3, endemicUptake_PB]; norm_num [PB]

example : q1 PB = 32 / 15 := q1_PB

example : q2 PB = 1 / 3 := q2_PB

example : q3 PB = 25 / 48 := q3_PB

example : charA1 PB = 127 / 40 := by
  rw [charA1, q1_PB, q3_PB, endemicUptake_PB]; norm_num [PB]

example : charA2 PB = 13 / 5 := by
  rw [charA2, q1_PB, q2_PB, q3_PB, endemicUptake_PB, I_PB]; norm_num [PB]

example : charA3 PB = 11 / 24 := by
  rw [charA3, q2_PB, q3_PB, endemicUptake_PB]; norm_num [PB]

-- `PA` has `p* = 13/40`, `I* = 1/25`, `q₁ = 54/25`, `q₂ = 2/5`, `q₃ = 13/40` and
-- `q₁ q₂ q₃ (q₁ q₃ + θ μ p* β I*) = (117/250)²`, so `W = 12129/5000`.
example : hopfIndex PA = 12129 / 5000 := by
  have hu : endemicUptake PA = 13 / 40 := by
    have h : (PA.δ + PA.θ * PA.μ * criticalCoverage PA) ^ 2 + 4 * PA.γ * (1 + PA.θ * PA.μ) =
        (13 / 16) ^ 2 := by norm_num [PA, criticalCoverage, R0]
    unfold endemicUptake
    rw [h, Real.sqrt_sq (by norm_num)]
    norm_num [PA, criticalCoverage, R0]
  have hI : endemicEquilibrium PA 1 = 1 / 25 := by
    change PA.μ / (PA.ν + PA.μ) * (criticalCoverage PA - endemicUptake PA) = _
    rw [hu]; norm_num [PA, criticalCoverage, R0]
  have h1 : q1 PA = 54 / 25 := by rw [q1, hI]; norm_num [PA]
  have h2 : q2 PA = 2 / 5 := by rw [q2, hI]; norm_num [PA]
  have h3 : q3 PA = 13 / 40 := by rw [q3, hu]; norm_num [PA]
  have hX : q1 PA * q2 PA * q3 PA *
      (q1 PA * q3 PA + PA.θ * PA.μ * endemicUptake PA * (PA.β * endemicEquilibrium PA 1)) =
      (117 / 250) ^ 2 := by
    rw [h1, h2, h3, hu, hI]; norm_num [PA]
  rw [hopfIndex, hX, Real.sqrt_sq (by norm_num), h1, h3, hu, hI]
  norm_num [PA]

-- `PG` has `γ = 1/18 ≠ 0`, so `q₃ = 1/2` differs from `p* = 1/3`: `I* = 1/14`, `q₁ = 16/7`,
-- `q₂ = 2/3` and `q₁ q₂ q₃ (q₁ q₃ + θ μ p* β I*) = (20/21)²`, so `W = 1991/441`.
example : hopfIndex PG = 1991 / 441 := by
  have hu : endemicUptake PG = 1 / 3 := by
    have h : (PG.δ + PG.θ * PG.μ * criticalCoverage PG) ^ 2 + 4 * PG.γ * (1 + PG.θ * PG.μ) =
        (2 / 3) ^ 2 := by norm_num [PG, criticalCoverage, R0]
    unfold endemicUptake
    rw [h, Real.sqrt_sq (by norm_num)]
    norm_num [PG, criticalCoverage, R0]
  have hI : endemicEquilibrium PG 1 = 1 / 14 := by
    change PG.μ / (PG.ν + PG.μ) * (criticalCoverage PG - endemicUptake PG) = _
    rw [hu]; norm_num [PG, criticalCoverage, R0]
  have h1 : q1 PG = 16 / 7 := by rw [q1, hI]; norm_num [PG]
  have h2 : q2 PG = 2 / 3 := by rw [q2, hI]; norm_num [PG]
  have h3 : q3 PG = 1 / 2 := by rw [q3, hu]; norm_num [PG]
  have hX : q1 PG * q2 PG * q3 PG *
      (q1 PG * q3 PG + PG.θ * PG.μ * endemicUptake PG * (PG.β * endemicEquilibrium PG 1)) =
      (20 / 21) ^ 2 := by
    rw [h1, h2, h3, hu, hI]; norm_num [PG]
  rw [hopfIndex, hX, Real.sqrt_sq (by norm_num), h1, h3, hu, hI]
  norm_num [PG]

/-! ### The Jacobian matrix -/

example : jacobian PB xs = !![-14 / 5, -2, -2; 4 / 5, -1 / 2, 0; 9 / 80, 9 / 32, -63 / 80] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian, PB, xs]

/-! ### Linear stability of `E^P` around `γ̄ = 7/8`, from the characteristic polynomial -/

-- The characteristic polynomial at `E^P` has roots `-μ`, `-(ν + μ)` and `k (γ̄ - γ)`.
private lemma isRoot_vaccinated (γ : ℝ) (z : ℂ) :
    (linCharpoly (vectorField { PB with γ := γ }) vaccinatedEquilibrium).IsRoot z ↔
      z = -2 ∨ z = -(5 / 2) ∨ z = ((3 * (7 / 8 - γ) : ℝ) : ℂ) := by
  have e : ((jacobian { PB with γ := γ } vaccinatedEquilibrium).charpoly.map
      Complex.ofRealHom).eval z = (z + 2) * (z + 5 / 2) * (z - ((3 * (7 / 8 - γ) : ℝ) : ℂ)) := by
    rw [Polynomial.eval_map, Matrix.charpoly, Matrix.det_fin_three]
    simp [jacobian, vaccinatedEquilibrium, PB]
    ring
  rw [linCharpoly_eq_charpoly, IsRoot.def, e]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

example : IsLinearlyStable { PB with γ := 9 / 8 } vaccinatedEquilibrium := by
  intro z hz
  rcases (isRoot_vaccinated (9 / 8) z).1 hz with rfl | rfl | rfl <;> norm_num

example : IsLinearlyUnstable PB vaccinatedEquilibrium :=
  ⟨((3 * (7 / 8 - 1 / 16) : ℝ) : ℂ), (isRoot_vaccinated (1 / 16) _).2 (Or.inr (Or.inr rfl)),
    by norm_num⟩

example : ¬ IsLinearlyStable PB vaccinatedEquilibrium := fun h => by
  have := h _ ((isRoot_vaccinated (1 / 16) _).2 (Or.inr (Or.inr rfl)))
  norm_num at this

-- At `γ = γ̄` the eigenvalue `0` makes `E^P` neither linearly stable nor linearly unstable.
example : ¬ IsLinearlyStable { PB with γ := 7 / 8 } vaccinatedEquilibrium := fun h => by
  have := h _ ((isRoot_vaccinated (7 / 8) _).2 (Or.inr (Or.inr rfl)))
  norm_num at this

example : ¬ IsLinearlyUnstable { PB with γ := 7 / 8 } vaccinatedEquilibrium := by
  rintro ⟨z, hz, hre⟩
  rcases (isRoot_vaccinated (7 / 8) z).1 hz with rfl | rfl | rfl <;> norm_num at hre

end DomainsTest.Biology.Epidemiology.IncidenceDrivenVaccinationGame
