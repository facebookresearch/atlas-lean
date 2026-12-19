/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ErlangSIRIsolation

/-! Tests for optimal isolation in the Erlang SIR model: the field and the running cost at a
two-stage state, the first-stage formula of the field for every number of stages, the cost over
an empty horizon, and the existence theorem with two stages, both with an isolation bound
`u_max = 1` and with `u_max = 0`, where the optimal control vanishes almost everywhere. -/

@[expose] public section

open MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.ErlangSIRIsolation

open WantedExt.Biology.ErlangSIRIsolationWanted

/-- Two stages, `β = γ = 1` (so `μ = 2`), `u = 1/2`, `S = 2`, `Y₁ = 1`, `Y₂ = 3`:
`S' = -6`, `Y₁' = 6 - 1/2 - 2 = 7/2` and `Y₂' = 6 - 3/2 - 2 * (3 - 1) = 1/2`. -/
example : field 2 1 1 (1 / 2) ![2, 1, 3] 0 = -6 ∧
    field 2 1 1 (1 / 2) ![2, 1, 3] (0 : Fin 2).succ = 7 / 2 ∧
    field 2 1 1 (1 / 2) ![2, 1, 3] (1 : Fin 2).succ = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [field, Fin.cases_zero, Fin.cases_succ] <;> norm_num

/-- The first infectious coordinate: `Y₁' = β S Yₙ - (μ + u) Y₁` for every `n ≥ 1`. -/
example (n : ℕ) (β γ u : ℝ) (x : State (n + 1)) :
    field (n + 1) β γ u x (0 : Fin (n + 1)).succ =
      β * x 0 * x (Fin.last (n + 1)) - ((n + 1 : ℕ) * γ + u) * x (0 : Fin (n + 1)).succ := by
  simp only [field, Fin.cases_succ, Fin.val_zero, ite_true, sub_zero]
  ring

/-- The running cost `A u + β S Y₂` at the same state with `A = 3`: `3/2 + 6 = 15/2`. -/
example : runningCost 2 1 3 (1 / 2) ![2, 1, 3] = 15 / 2 := by
  norm_num [runningCost]

/-- Over an empty horizon the cost vanishes. -/
example (n : ℕ) (β A : ℝ) (u : ℝ → ℝ) (x : ℝ → State n) : cost n β A u x 0 = 0 := by
  simp [cost]

/-- The initial cumulative counts `Y₁ = 1 ≤ Y₂ = 2` are ordered. -/
theorem ordered : Monotone (fun i : Fin 2 => (![1, 1, 2] : State 2) i.succ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- With two stages, `β = γ = 1`, isolation bound `1`, isolation cost `A = 1`, `ε = 1/2` and
the initial state `S = 1`, `Y₁ = 1`, `Y₂ = 2`, an optimal isolation control exists. -/
example : ∃ u : ℝ → ℝ, ∃ x : ℝ → State 2, ∃ T : ℝ,
    IsAdmissible 2 1 1 1 1 (1 / 2) ![1, 1, 2] u x T ∧
      ∀ (v : ℝ → ℝ) (y : ℝ → State 2) (τ : ℝ),
        IsAdmissible 2 1 1 1 1 (1 / 2) ![1, 1, 2] v y τ →
          cost 2 1 1 u x T ≤ cost 2 1 1 v y τ :=
  exists_optimal_isolation 2 1 1 1 1 (1 / 2) ![1, 1, 2] (by norm_num) one_pos one_pos
    zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num) ordered (by norm_num)

/-- The edge case `u_max = 0`: an optimal control exists, and it vanishes almost everywhere on
`[0, T]`, so that it is the uncontrolled epidemic up to its extinction time. -/
example : ∃ u : ℝ → ℝ, ∃ x : ℝ → State 2, ∃ T : ℝ,
    IsAdmissible 2 1 1 0 1 (1 / 2) ![1, 1, 2] u x T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), u t = 0) ∧
      ∀ (v : ℝ → ℝ) (y : ℝ → State 2) (τ : ℝ),
        IsAdmissible 2 1 1 0 1 (1 / 2) ![1, 1, 2] v y τ →
          cost 2 1 1 u x T ≤ cost 2 1 1 v y τ := by
  obtain ⟨u, x, T, h, hle⟩ := exists_optimal_isolation 2 1 1 0 1 (1 / 2) ![1, 1, 2]
    (by norm_num) one_pos one_pos le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num) ordered (by norm_num)
  refine ⟨u, x, T, h, ?_, hle⟩
  filter_upwards [h.2.2.1] with t ht
  exact le_antisymm ht.2 ht.1

end DomainsTest.Biology.Epidemiology.ErlangSIRIsolation
