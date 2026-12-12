/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.FractionalQuarantineAsymptomatic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the fractional quarantine model with asymptomatic carriers

Synthetic parameters `P q` of order `1` (recruitment `6`, symptomatic probability `1 / 2`, traced
fraction `q`, every other parameter `1`) are admissible for `q ∈ [0, 1]`, a non-vacuity witness
for `Parameters.IsAdmissible`. For them `R₀ = (1 - q) · 5 / 2`, the spectral radius of `F V⁻¹` at
`q = 0`; the constant disease-free state is a solution, both at order `1` and at the fractional
order `1 / 2`, a non-vacuity witness for `IsSolution`;
tracing `7 / 10` of contacts, more than `1 - 2 / 5`, brings `R₀` below `1`; and without
quarantine the endemic equilibrium is `(12 / 5, 3 / 5, 9 / 10, 0, 0, 3 / 10, 9 / 5)`, which
`endemic_equilibrium` shows is the only one.
-/

namespace DomainsTest.Biology.Epidemiology.FractionalQuarantineAsymptomatic

open Domains.Biology.Epidemiology.FractionalQuarantineAsymptomatic
open MathlibExt.Biology.Epidemiology

/-- Synthetic parameters: order `1`, recruitment `6`, symptomatic probability `1 / 2`, traced
fraction `q`, and every other parameter `1`. -/
noncomputable def P (q : ℝ) : Parameters where
  α := 1
  Λ := 6
  c := 1
  β := 1
  q := q
  θ := 1
  ρ := 1 / 2
  ℓ := 1
  μ := 1
  δI := 1
  γI := 1
  αI := 1
  γA := 1
  αA := 1
  δq := 1
  αE := 1
  γH := 1
  αR := 1

/-- Non-vacuity of `Parameters.IsAdmissible`: `P q` satisfies it for `q ∈ [0, 1]`. -/
theorem P_isAdmissible {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : (P q).IsAdmissible := by
  constructor <;> norm_num [P, h₀, h₁]

/-- `R₀ = (1 - q) · 5 / 2` for `P q`: `ψ = 6 (1 - q)`, `η = 3` and `ξ = 2`. -/
theorem R0_P (q : ℝ) : (P q).R0 = (1 - q) * (5 / 2) := by
  norm_num [Parameters.R0, Parameters.ψ, Parameters.η, Parameters.ξ, P]
  ring

/-- The spectral radius of the next-generation matrix of `P 0` is `5 / 2`. -/
example : NextGenerationMatrix.R0 (newInfectionMatrix (P 0)) (transferMatrix (P 0)) = 5 / 2 := by
  rw [nextGenerationMatrix_R0 (P_isAdmissible le_rfl zero_le_one), R0_P]
  norm_num

/-- Non-vacuity of `IsSolution`: at order `1` the constant disease-free state solves the model. -/
example : IsSolution (P 0) (fun _ => dfe (P 0)) := by
  have hf := ((field_eq_zero_and_iff_eq_dfe (P_isAdmissible le_rfl zero_le_one) _).2 rfl).1
  refine ⟨continuousOn_const, fun t ht i => ⟨ht, ?_⟩⟩
  rw [hf]
  simp only [P, ite_true]
  exact hasDerivAt_const _ _

/-- The parameters `P 0` with the fractional order `1 / 2`. -/
noncomputable def Phalf : Parameters := { P 0 with α := 1 / 2 }

/-- `Phalf` is admissible. -/
theorem Phalf_isAdmissible : Phalf.IsAdmissible := by
  constructor <;> norm_num [Phalf, P]

/-- Non-vacuity of `IsSolution` at a fractional order: at order `1 / 2` the constant disease-free
state solves the model, its Caputo derivative being `0`. -/
example : IsSolution Phalf (fun _ => dfe Phalf) := by
  have hf := ((field_eq_zero_and_iff_eq_dfe Phalf_isAdmissible _).2 rfl).1
  have h1 : Phalf.α ≠ 1 := by norm_num [Phalf]
  refine ⟨continuousOn_const, fun t ht i => ⟨ht, ?_⟩⟩
  rw [hf, ite_eq_right h1]
  refine ⟨by norm_num [Phalf], by norm_num [Phalf], differentiableOn_const _, by simp, by simp⟩

/-- Tracing `7 / 10` of contacts, more than `1 - 1 / R₀|_{q = 0} = 3 / 5`, brings `R₀` below
`1`. -/
example : (P (7 / 10)).R0 < 1 := by
  rw [R0_lt_one_iff (P_isAdmissible (by norm_num) (by norm_num))]
  have h : ({ P (7 / 10) with q := 0 } : Parameters).R0 = (P 0).R0 := rfl
  rw [h, R0_P]
  norm_num [P]

/-- Without quarantine, `(12 / 5, 3 / 5, 9 / 10, 0, 0, 3 / 10, 9 / 5)` is a positive endemic
equilibrium of `P 0`, whose `R₀ = 5 / 2 > 1`. -/
theorem isEndemicEquilibrium_P :
    IsEndemicEquilibrium (P 0) ![12 / 5, 3 / 5, 9 / 10, 0, 0, 3 / 10, 9 / 5] := by
  refine ⟨?_, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  funext i
  fin_cases i <;> norm_num [field, Parameters.η, Parameters.ξ, P]

/-- It is the only positive endemic equilibrium of `P 0`, and it has the formulas of
`endemic_equilibrium`. -/
example (x : Fin 7 → ℝ) (hx : IsEndemicEquilibrium (P 0) x) :
    x = ![12 / 5, 3 / 5, 9 / 10, 0, 0, 3 / 10, 9 / 5] ∧ x 0 = 6 / (1 * (5 / 2)) := by
  have h := endemic_equilibrium (P_isAdmissible le_rfl zero_le_one) rfl (by norm_num [P])
  refine ⟨h.2.1 x _ hx isEndemicEquilibrium_P, ?_⟩
  rw [(h.2.2 x hx).1, R0_P]
  norm_num [P]

end DomainsTest.Biology.Epidemiology.FractionalQuarantineAsymptomatic
