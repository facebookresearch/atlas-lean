/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for the SIRS epidemic population game under perturbed best responses

Witnesses for `convergence_and_local_rate`, with two strategies of transmission rates
`β⃗ = (2, 4)`, the logit rule (`μ = 1`), `γ = ψ = 1`, `θ = 0` (so `σ = ω = 1` and `η = 1/2`),
`κ = υ = 1`, the target `β̄ = 3`, the stationary reward `r̄ = 0` and zero costs:

* the derived quantities: `Ī = Î(3) = R̂(3) = 1/3`, `c̃ = 0`, `p₀ = 0`, the reward `r = q β⃗`, the
  planner's rate vanishes at `(1/3, 1/3, 3)` and is `1/2 log (4/3) + 17/18` at `(1/3, 1/3, 2)`;
* the constant state `(I, R, q, x) = (1/3, 1/3, 0, (1/2, 1/2))` is a solution, with `𝓑 = 3`; it
  satisfies every hypothesis of item 1 (with `𝓑_min = 2`), so item 1 applies to it;
* every population state `x` in the simplex has `𝓑 = β⃗ ⬝ᵥ x ≥ 2 = β⃗₁ > σ`;
* `(β*, r*, I*) = (3, 0, 1/3)` is feasible with budget `c* = 0`, so item 2 applies, with the
  long-run average reward tending to `0`;
* item 3 applies with `μ = 1`, and `q̄ = 0` solves `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + p₀)`;
* with the target `β̄ = 3/2` below both rates instead, no `q̄` solves that equation, which is why
  the theorem asks for `β⃗ᵢ < β̄` for some `i`.
-/

open Filter
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.EpidemicPopulationGamePBR

open Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
open MathlibExt.GameTheory.PerturbedBestResponse

-- Two strategies with rates `(2, 4)`, `γ = ψ = 1`, `θ = 0`, `κ = υ = 1`, `β̄ = 3`, `r̄ = 0` and
-- zero costs.
private noncomputable def epgParams : Parameters 2 where
  β := ![2, 4]
  γ := 1
  ψ := 1
  θ := 0
  κ := 1
  υ := 1
  βbar := 3
  rbar := 0
  c := fun _ => 0

-- `σ = γ + θ = 1`.
private theorem epgParams_σ : epgParams.σ = 1 := by norm_num [Parameters.σ, epgParams]

-- `ω = ψ + θ = 1`.
private theorem epgParams_ω : epgParams.ω = 1 := by norm_num [Parameters.ω, epgParams]

-- `η = ω / (ω + γ) = 1/2`.
private theorem epgParams_η : epgParams.η = 1 / 2 := by
  rw [Parameters.η, epgParams_ω]; norm_num [epgParams]

-- `Ī = η (1 - σ / β̄) = 1/3`.
private theorem epgParams_Ibar : epgParams.Ibar = 1 / 3 := by
  rw [Parameters.Ibar, epgParams_η, epgParams_σ]; norm_num [epgParams]

-- `Î(3) = η (1 - σ / 3) = 1/3`.
private theorem epgParams_Ihat : epgParams.Ihat 3 = 1 / 3 := by
  rw [Parameters.Ihat, epgParams_η, epgParams_σ]; norm_num

-- `R̂(3) = (1 - η) (1 - σ / 3) = 1/3`.
private theorem epgParams_Rhat : epgParams.Rhat 3 = 1 / 3 := by
  rw [Parameters.Rhat, epgParams_η, epgParams_σ]; norm_num

-- Zero costs give `c̃ = 0`.
private theorem epgParams_ctilde (I : ℝ) : epgParams.ctilde I = 0 := by
  funext i; simp [Parameters.ctilde, epgParams]

-- `p₀ = r̄ - c̃(Ī) = 0`.
private theorem epgParams_payoffBase : epgParams.payoffBase = 0 := by
  rw [Parameters.payoffBase, epgParams_ctilde]; simp [epgParams]

/-- The derived quantities: `σ = ω = 1`, `η = 1/2`, `Ī = Î(3) = R̂(3) = 1/3`, `c̃ = 0` and
`p₀ = r̄ - c̃(Ī) = 0`. -/
example : epgParams.σ = 1 ∧ epgParams.ω = 1 ∧ epgParams.η = 1 / 2 ∧ epgParams.Ibar = 1 / 3 ∧
    epgParams.Ihat 3 = 1 / 3 ∧ epgParams.Rhat 3 = 1 / 3 ∧ epgParams.ctilde (1 / 5) = 0 ∧
    epgParams.payoffBase = 0 :=
  ⟨epgParams_σ, epgParams_ω, epgParams_η, epgParams_Ibar, epgParams_Ihat, epgParams_Rhat,
    epgParams_ctilde _, epgParams_payoffBase⟩

/-- With zero costs and `r̄ = 0` the reward is `r = q β⃗`. -/
example (I q : ℝ) : epgParams.reward I q = q • ![2, 4] := by
  rw [Parameters.reward, epgParams_ctilde, epgParams_ctilde]
  simp [epgParams]

-- The planner's rate vanishes at `(1/3, 1/3, 3)`.
private theorem epgParams_plannerRate : epgParams.plannerRate (1 / 3) (1 / 3) 3 = 0 := by
  rw [Parameters.plannerRate, epgParams_Ihat, epgParams_Rhat]
  norm_num [epgParams]

/-- The planner's rate vanishes at the equilibrium `(I, R, 𝓑) = (1/3, 1/3, 3)`. -/
example : epgParams.plannerRate (1 / 3) (1 / 3) 3 = 0 := epgParams_plannerRate

/-- Away from the equilibrium, at `(I, R, 𝓑) = (1/3, 1/3, 2)`, where `Î = R̂ = 1/4`, the planner's
rate is `(1/4 - 1/3) + (1/2) (log (1/3) - log (1/4)) + (3 - 2) + 2 (1/3 - 1/4) (1/2 - 1/3)`. -/
example : epgParams.plannerRate (1 / 3) (1 / 3) 2 =
    1 / 2 * (Real.log (1 / 3) - Real.log (1 / 4)) + 17 / 18 := by
  have hIh : epgParams.Ihat 2 = 1 / 4 := by
    rw [Parameters.Ihat, epgParams_η, epgParams_σ]; norm_num
  have hRh : epgParams.Rhat 2 = 1 / 4 := by
    rw [Parameters.Rhat, epgParams_η, epgParams_σ]; norm_num
  rw [Parameters.plannerRate, hIh, hRh, epgParams_η]
  norm_num [epgParams]
  ring

-- The logit choice at the zero payoff is `(1/2, 1/2)`.
private theorem choice_zero :
    choice (entropyPerturbation (ι := Fin 2) 1) 0 = ![1 / 2, 1 / 2] := by
  rw [choice_entropy one_pos]
  funext i
  fin_cases i <;> norm_num [Real.softmax, Fin.sum_univ_two]

-- The constant equilibrium state is a solution of the closed loop.
private theorem isSolution_const :
    IsSolution epgParams (entropyPerturbation 1) (fun _ => 1 / 3) (fun _ => 1 / 3) (fun _ => 0)
      (fun _ => ![1 / 2, 1 / 2]) where
  infected t _ := (hasDerivWithinAt_const t _ _).congr_deriv (by
    rw [epgParams_σ]; norm_num [epgParams, dotProduct, Fin.sum_univ_two])
  recovered t _ := (hasDerivWithinAt_const t _ _).congr_deriv (by
    rw [epgParams_ω]; norm_num [epgParams])
  planner t _ := (hasDerivWithinAt_const t _ _).congr_deriv (by
    have hB : epgParams.β ⬝ᵥ ![1 / 2, 1 / 2] = 3 := by
      norm_num [epgParams, dotProduct, Fin.sum_univ_two]
    rw [hB, epgParams_plannerRate])
  population t _ := (hasDerivWithinAt_const t _ _).congr_deriv (by
    have hp : epgParams.reward (1 / 3) 0 - epgParams.c (1 / 3) = 0 := by
      rw [Parameters.reward, epgParams_ctilde, epgParams_ctilde]
      funext i; simp [epgParams]
    rw [hp, choice_zero, sub_self])

/-- The constant state `(1/3, 1/3, 0, (1/2, 1/2))` solves the closed loop. -/
example : IsSolution epgParams (entropyPerturbation 1) (fun _ => 1 / 3) (fun _ => 1 / 3)
    (fun _ => 0) (fun _ => ![1 / 2, 1 / 2]) := isSolution_const

/-- Item 1 applies to the constant solution: all its hypotheses hold, with `𝓑_min = 2 > σ = 1`
and `β⃗₁ = 2 < β̄ = 3 < 4 = β⃗₂`, and it gives `I(t) → η (1 - σ / β̄) = 1/3`. -/
example : Tendsto (fun _ : ℝ => (1 / 3 : ℝ)) atTop
    (𝓝 (epgParams.η * (1 - epgParams.σ / epgParams.βbar))) := by
  obtain ⟨-, -, -, -, hI, -, -⟩ := (convergence_and_local_rate (n := 2)).1 epgParams
    (entropyPerturbation 1) (isAdmissiblePerturbation_entropy one_pos)
    (fun i => by fin_cases i <;> norm_num [epgParams]) (by norm_num [epgParams])
    (by rw [epgParams_ω]; norm_num) (by norm_num [epgParams]) (by norm_num [epgParams])
    ⟨0, by norm_num [epgParams]⟩ ⟨1, by norm_num [epgParams]⟩ _ _ _ _ isSolution_const
    (by norm_num) ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩ 2
    (by rw [epgParams_σ]; norm_num) (fun t _ => by
      norm_num [epgParams, dotProduct, Fin.sum_univ_two])
  exact hI

/-- Every population state in the simplex has mean transmission rate `𝓑 = β⃗ ⬝ᵥ x ≥ 2`, and
`2 > σ = 1`. -/
example (x : Fin 2 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) :
    2 ≤ epgParams.β ⬝ᵥ x ∧ epgParams.σ < 2 := by
  refine ⟨?_, by rw [epgParams_σ]; norm_num⟩
  rw [Fin.sum_univ_two] at hx1
  have := hx0 1
  simp only [epgParams, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith

-- `(3, 0, 1/3)` is feasible with budget `0`.
private theorem isFeasible_epg :
    IsFeasible epgParams (entropyPerturbation 1) 0 3 0 (1 / 3) := by
  have hc : (0 : Fin 2 → ℝ) - epgParams.ctilde (1 / 3) = 0 := by
    rw [epgParams_ctilde, sub_zero]
  refine ⟨by rw [epgParams_σ]; norm_num, by change (3 : ℝ) < ![(2 : ℝ), 4] 1; norm_num,
    fun i => le_rfl,
    by norm_num, by norm_num, by simp, ?_, ?_⟩
  · rw [hc, choice_zero]
    norm_num [epgParams, dotProduct, Fin.sum_univ_two]
  · rw [epgParams_η, epgParams_σ]; norm_num

/-- `(β*, r*, I*) = (3, 0, 1/3)` is feasible for the budget `c* = 0`. -/
example : IsFeasible epgParams (entropyPerturbation 1) 0 3 0 (1 / 3) := isFeasible_epg

/-- Item 2 applies to the constant solution with the feasible design `(3, 0, 1/3)`: it gives
`r(t) → r* = 0` and the long-run average reward `r(t) ⬝ᵥ x(t) → 0 ⬝ᵥ C(0 - c̃(1/3)) = 0`. -/
example : Tendsto (fun t => epgParams.reward ((fun _ : ℝ => (1 / 3 : ℝ)) t)
      ((fun _ : ℝ => (0 : ℝ)) t)) atTop (𝓝 0) ∧
    Tendsto (fun t => epgParams.reward ((fun _ : ℝ => (1 / 3 : ℝ)) t)
      ((fun _ : ℝ => (0 : ℝ)) t) ⬝ᵥ (fun _ : ℝ => ![(1 / 2 : ℝ), 1 / 2]) t) atTop (𝓝 0) := by
  obtain ⟨-, -, hr, havg, -⟩ := (convergence_and_local_rate (n := 2)).2.1 epgParams
    (entropyPerturbation 1) (isAdmissiblePerturbation_entropy one_pos)
    (fun i => by fin_cases i <;> norm_num [epgParams]) (by norm_num [epgParams])
    (by rw [epgParams_ω]; norm_num) (by norm_num [epgParams]) (by norm_num [epgParams])
    0 3 (1 / 3) 0 isFeasible_epg rfl rfl continuousAt_const _ _ _ _ isSolution_const
    (by norm_num) ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩ 2
    (by rw [epgParams_σ]; norm_num) (fun t _ => by
      norm_num [epgParams, dotProduct, Fin.sum_univ_two])
  rw [zero_dotProduct] at havg
  exact ⟨hr, havg⟩

/-- Item 3 applies with `μ = 1` (it gives an equilibrium planner state and a threshold `υ₀`),
and `q̄ = 0` solves `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + p₀)`. -/
example : (∃ qbar : ℝ, epgParams.β ⬝ᵥ choice (entropyPerturbation 1)
      (qbar • epgParams.β + epgParams.payoffBase) = epgParams.βbar) ∧
    epgParams.β ⬝ᵥ choice (entropyPerturbation 1)
      ((0 : ℝ) • epgParams.β + epgParams.payoffBase) = epgParams.βbar := by
  refine ⟨?_, ?_⟩
  · obtain ⟨qbar, hq, -⟩ := (convergence_and_local_rate (n := 2)).2.2 epgParams 1 one_pos
      (fun i => by fin_cases i <;> norm_num [epgParams]) (by norm_num [epgParams])
      (by rw [epgParams_ω]; norm_num) (by norm_num [epgParams])
      (by rw [epgParams_σ]; norm_num [epgParams]) ⟨0, by norm_num [epgParams]⟩
      ⟨1, by norm_num [epgParams]⟩
    exact ⟨qbar, hq⟩
  · rw [zero_smul, zero_add, epgParams_payoffBase, choice_zero]
    norm_num [epgParams, dotProduct, Fin.sum_univ_two]

/-- With the target `β̄ = 3/2` below both rates `2` and `4`, no planner state `q̄` solves
`β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + p₀)`, as `β⃗ ⬝ᵥ C(p) > 2` for every payoff `p`. -/
example (qbar : ℝ) (p₀ : Fin 2 → ℝ) :
    epgParams.β ⬝ᵥ choice (entropyPerturbation 1) (qbar • epgParams.β + p₀) ≠ 3 / 2 := by
  obtain ⟨⟨hpos, hsum⟩, -⟩ :=
    choice_spec (isAdmissiblePerturbation_entropy (ι := Fin 2) one_pos) (qbar • epgParams.β + p₀)
  set y := choice (entropyPerturbation 1) (qbar • epgParams.β + p₀)
  rw [Fin.sum_univ_two] at hsum
  have h1 := hpos 1
  have hB : epgParams.β ⬝ᵥ y = 2 * y 0 + 4 * y 1 := by
    simp [epgParams, dotProduct, Fin.sum_univ_two]
  rw [hB]
  intro h
  linarith

end DomainsTest.Biology.Epidemiology.EpidemicPopulationGamePBR
