/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SISIReinfectionVaccination

/-!
# Tests for the SISI model with vaccination and reinfection

Concrete checks of `Domains.Biology.Epidemiology.SISIReinfectionVaccination`, computed by
unfolding the definitions:

* `P₁`, whose seven parameters take pairwise-distinct values, none equal to `1`: it is
  admissible, and its exit rate, every entry of its field at the state `x₁` (four
  pairwise-distinct entries), the infected level and total population of `x₁`, its disease-free
  state, `R₀ = 33/20`, every entry of `F`, `V`, `C` and `D`, entries of every block of its
  Jacobian, the coefficients `𝒜 = 1/60`, `ℬ = 3/40`, `𝒞 = -13/60`, its endemic level `2`, and
  every entry of `endemicState P₁ 2` (an equilibrium of its field) and `endemicState P₁ 3` are
  evaluated;
* `P₃`, admissible with `ℬ = -128/75 < 0`: its endemic level `3`;
* membership in `invariantRegion P₁` (where `Λ / μ = 10`) of `x₁`, of the zero state, of a state
  with zero entries and total population exactly `10`, and non-membership of four states with one
  negative entry and of a state with total population `21/2`;
* `Pzero` and `Pone`, admissible parameter sets at the endpoints of every closed range of
  `Params.Valid`, and nine parameter sets that each break exactly one condition of it.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.SISIReinfectionVaccination

open Domains.Biology.Epidemiology.SISIReinfectionVaccination Matrix

/-- **Test parameters with distinct values.** `Λ = 5`, `μ = 1/2`, `μ' = 1/6`, `α = 2/3`,
`β = 1/4`, `δ = 2/5`, `υ = 1/5`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (2) (an instance of
that model). -/
noncomputable def P₁ : Params where
  Λ := 5
  μ := 1 / 2
  μ' := 1 / 6
  α := 2 / 3
  β := 1 / 4
  δ := 2 / 5
  υ := 1 / 5

/-- **Test parameters with `ℬ < 0`.** `Λ = 4`, `μ = 2/5`, `μ' = 3/5`, `α = 2/3`, `β = 2`,
`δ = 1/5`, `υ = 1/3`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (2) (an instance of
that model). -/
noncomputable def P₃ : Params where
  Λ := 4
  μ := 2 / 5
  μ' := 3 / 5
  α := 2 / 3
  β := 2
  δ := 1 / 5
  υ := 1 / 3

/-- **Lower boundary parameters.** `μ = 1/2` and `Λ`, `μ'`, `α`, `β`, `δ`, `υ` all `0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2. -/
noncomputable def Pzero : Params where
  Λ := 0
  μ := 1 / 2
  μ' := 0
  α := 0
  β := 0
  δ := 0
  υ := 0

/-- **Upper boundary parameters.** `P₁` with `δ = υ = 1`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2. -/
noncomputable def Pone : Params := { P₁ with δ := 1, υ := 1 }

/-- **Test state with distinct entries.** `(I₁, I₂ | S, S₁) = (1/3, 1/7 | 5/2, 3/4)`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (2) (a state of that
model). -/
noncomputable def x₁ : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![1 / 3, 1 / 7] ![5 / 2, 3 / 4]

/-! ### Admissible parameters -/

example : P₁.Valid := by constructor <;> norm_num [P₁]
example : P₃.Valid := by constructor <;> norm_num [P₃]
example : Pzero.Valid := by constructor <;> norm_num [Pzero]
example : Pone.Valid := by constructor <;> norm_num [Pone, P₁]
example : ¬ Params.Valid { P₁ with Λ := -1 } := fun h => by
  have := h.Λ_nonneg
  norm_num at this
example : ¬ Params.Valid { P₁ with μ := 0 } := fun h => by
  have := h.μ_pos
  norm_num at this
example : ¬ Params.Valid { P₁ with μ' := -1 } := fun h => by
  have := h.μ'_nonneg
  norm_num at this
example : ¬ Params.Valid { P₁ with α := -1 } := fun h => by
  have := h.α_nonneg
  norm_num at this
example : ¬ Params.Valid { P₁ with β := -1 } := fun h => by
  have := h.β_nonneg
  norm_num at this
example : ¬ Params.Valid { P₁ with δ := -1 } := fun h => by
  have := h.δ_nonneg
  norm_num at this
example : ¬ Params.Valid { P₁ with δ := 2 } := fun h => by
  have := h.δ_le_one
  norm_num at this
example : ¬ Params.Valid { P₁ with υ := -1 } := fun h => by
  have := h.υ_nonneg
  norm_num at this
example : ¬ Params.Valid { P₁ with υ := 2 } := fun h => by
  have := h.υ_le_one
  norm_num at this

/-! ### The model -/

example : P₁.exitRate = 4 / 3 := by norm_num [Params.exitRate, P₁]
example : infected x₁ = 10 / 21 := by norm_num [infected, x₁]
example : totalPopulation x₁ = 313 / 84 := by
  norm_num [totalPopulation, x₁, Fintype.sum_sum_type, Fin.sum_univ_two]
example : field P₁ x₁ (.inl 0) = -37 / 252 := by
  norm_num [field, infected, x₁, P₁, Params.exitRate]
example : field P₁ x₁ (.inl 1) = -13 / 84 := by
  norm_num [field, infected, x₁, P₁, Params.exitRate]
example : field P₁ x₁ (.inr 0) = 103 / 42 := by
  norm_num [field, infected, x₁, P₁, Params.exitRate]
example : field P₁ x₁ (.inr 1) = 457 / 504 := by
  norm_num [field, infected, x₁, P₁, Params.exitRate]

/-! ### The region `Ω` -/

example : x₁ ∈ invariantRegion P₁ := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with i | i <;> fin_cases i <;> norm_num [x₁]
  · norm_num [totalPopulation, x₁, P₁, Fintype.sum_sum_type, Fin.sum_univ_two]
example : (Sum.elim ![0, 1] ![9, 0] : Fin 2 ⊕ Fin 2 → ℝ) ∈ invariantRegion P₁ := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with i | i <;> fin_cases i <;> norm_num
  · norm_num [totalPopulation, P₁, Fintype.sum_sum_type, Fin.sum_univ_two]
example : (0 : Fin 2 ⊕ Fin 2 → ℝ) ∈ invariantRegion P₁ := by
  refine ⟨le_rfl, ?_⟩
  norm_num [totalPopulation, P₁, Fintype.sum_sum_type, Fin.sum_univ_two]
example : (Sum.elim ![-1, 1] ![1, 1] : Fin 2 ⊕ Fin 2 → ℝ) ∉ invariantRegion P₁ := fun h => by
  have := h.1 (.inl 0)
  norm_num at this
example : (Sum.elim ![1, -1] ![1, 1] : Fin 2 ⊕ Fin 2 → ℝ) ∉ invariantRegion P₁ := fun h => by
  have := h.1 (.inl 1)
  norm_num at this
example : (Sum.elim ![1, 1] ![-1, 1] : Fin 2 ⊕ Fin 2 → ℝ) ∉ invariantRegion P₁ := fun h => by
  have := h.1 (.inr 0)
  norm_num at this
example : (Sum.elim ![1, 1] ![1, -1] : Fin 2 ⊕ Fin 2 → ℝ) ∉ invariantRegion P₁ := fun h => by
  have := h.1 (.inr 1)
  norm_num at this
example : (Sum.elim ![1, 1] ![8, 1 / 2] : Fin 2 ⊕ Fin 2 → ℝ) ∉ invariantRegion P₁ := fun h => by
  have := h.2
  norm_num [totalPopulation, P₁, Fintype.sum_sum_type, Fin.sum_univ_two] at this

/-! ### The disease-free equilibrium and the next-generation matrix -/

example : dfe P₁ = Sum.elim ![0, 0] ![8, 2] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [dfe, P₁]
example : reproductionNumber P₁ = 33 / 20 := by
  norm_num [reproductionNumber, P₁, Params.exitRate]
example : newInfections P₁ = !![2, 2; 1 / 5, 1 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [newInfections, P₁]
example : transitions P₁ = !![4 / 3, 0; 0, 4 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitions, P₁, Params.exitRate]
example : couplingBlock P₁ = !![-2, -2; 7 / 15, 7 / 15] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [couplingBlock, P₁]
example : uninfectedBlock P₁ = !![-1 / 2, 0; 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [uninfectedBlock, P₁]
example : dfeJacobian P₁ (.inl 0) (.inl 0) = 2 / 3 := by
  norm_num [dfeJacobian, newInfections, transitions, P₁, Params.exitRate]
example : dfeJacobian P₁ (.inl 0) (.inl 1) = 2 := by
  norm_num [dfeJacobian, newInfections, transitions, P₁, Params.exitRate]
example : dfeJacobian P₁ (.inl 1) (.inl 0) = 1 / 5 := by
  norm_num [dfeJacobian, newInfections, transitions, P₁, Params.exitRate]
example : dfeJacobian P₁ (.inl 1) (.inl 1) = -17 / 15 := by
  norm_num [dfeJacobian, newInfections, transitions, P₁, Params.exitRate]
example : dfeJacobian P₁ (.inl 0) (.inr 0) = 0 := by norm_num [dfeJacobian]
example : dfeJacobian P₁ (.inl 1) (.inr 1) = 0 := by norm_num [dfeJacobian]
example : dfeJacobian P₁ (.inr 0) (.inl 0) = -2 := by
  norm_num [dfeJacobian, couplingBlock, P₁]
example : dfeJacobian P₁ (.inr 1) (.inl 1) = 7 / 15 := by
  norm_num [dfeJacobian, couplingBlock, P₁]
example : dfeJacobian P₁ (.inr 0) (.inr 0) = -1 / 2 := by
  norm_num [dfeJacobian, uninfectedBlock, P₁]
example : dfeJacobian P₁ (.inr 0) (.inr 1) = 0 := by norm_num [dfeJacobian, uninfectedBlock]

/-! ### The endemic equilibrium -/

example : quadA P₁ = 1 / 60 := by norm_num [quadA, P₁]
example : quadB P₁ = 3 / 40 := by norm_num [quadB, P₁, Params.exitRate]
example : quadC P₁ = -13 / 60 := by norm_num [quadC, reproductionNumber, P₁, Params.exitRate]
example : quadB P₃ = -128 / 75 := by norm_num [quadB, P₃, Params.exitRate]
example : endemicState P₁ 2 = Sum.elim ![3 / 2, 1 / 2] ![4, 10 / 3] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [endemicState, P₁, Params.exitRate]
example : endemicState P₁ 3 = Sum.elim ![9 / 5, 27 / 32] ![16 / 5, 15 / 4] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [endemicState, P₁, Params.exitRate]
example : field P₁ (Sum.elim ![3 / 2, 1 / 2] ![4, 10 / 3]) = 0 := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [field, infected, P₁, Params.exitRate]
example : endemicLevel P₁ = 2 := by
  have hs : Real.sqrt (quadB P₁ ^ 2 - 4 * quadA P₁ * quadC P₁) = 17 / 120 := by
    rw [show quadB P₁ ^ 2 - 4 * quadA P₁ * quadC P₁ = (17 / 120) ^ 2 by
      norm_num [quadA, quadB, quadC, reproductionNumber, P₁, Params.exitRate]]
    exact Real.sqrt_sq (by norm_num)
  rw [endemicLevel, hs]
  norm_num [quadB, quadC, reproductionNumber, P₁, Params.exitRate]
example : endemicLevel P₃ = 3 := by
  have hs : Real.sqrt (quadB P₃ ^ 2 - 4 * quadA P₃ * quadC P₃) = 232 / 75 := by
    rw [show quadB P₃ ^ 2 - 4 * quadA P₃ * quadC P₃ = (232 / 75) ^ 2 by
      norm_num [quadA, quadB, quadC, reproductionNumber, P₃, Params.exitRate]]
    exact Real.sqrt_sq (by norm_num)
  rw [endemicLevel, hs]
  norm_num [quadB, quadC, reproductionNumber, P₃, Params.exitRate]

end DomainsTest.Biology.Epidemiology.SISIReinfectionVaccination
