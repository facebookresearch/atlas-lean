/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LockdownOptimalStopping

/-! Tests for the lockdown stopping model on the stochastic SIR chain: the size of the state space,
explicit generator entries for `N = 2` (an infection, a recovery, a forbidden transition and the
diagonal), the vanishing rows of the absorbing states, the boundary `i + r = N` where infection is
impossible, the continuation cost at an absorbing state, the costs of the source's baseline
parameters (a non-vacuity witness for `Params`), the admissibility of constant times as stopping
times, and the cost of never stopping with no running cost. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DomainsTest.Biology.Epidemiology.LockdownOptimalStopping

open Domains.Biology.Epidemiology.LockdownOptimalStopping

/-- For `N = 2` the state space `{(i, r) | i + r ≤ 2}` has `6` states. -/
example : Fintype.card (State 2) = 6 := by decide

/-- The states `(1, 0)`, `(2, 0)`, `(0, 1)`, `(1, 1)` and `(0, 0)` for `N = 2`. -/
abbrev s10 : State 2 := State.mk 1 0 (by norm_num)
abbrev s20 : State 2 := State.mk 2 0 (by norm_num)
abbrev s01 : State 2 := State.mk 0 1 (by norm_num)
abbrev s11 : State 2 := State.mk 1 1 (by norm_num)
abbrev s00 : State 2 := State.mk 0 0 (by norm_num)

/-- From `(1, 0)` with `N = 2`, `β = 2`, `γ = 3`: an infection to `(2, 0)` at rate
`λ = β i S / N = 2 · 1 · 1 / 2 = 1`. -/
example : generator 2 2 3 s10 s20 = 1 := by
  rw [generator_of_ne (by decide)]
  norm_num [jumpRate, infectionRate, State.susceptible]

/-- From `(1, 0)`: a recovery to `(0, 1)` at rate `μ = γ i = 3`. -/
example : generator 2 2 3 s10 s01 = 3 := by
  rw [generator_of_ne (by decide)]
  norm_num [jumpRate, recoveryRate]

/-- From `(1, 0)` the chain cannot move to `(1, 1)`. -/
example : generator 2 2 3 s10 s11 = 0 := by
  rw [generator_of_ne (by decide)]
  norm_num [jumpRate]

/-- The diagonal entry at `(1, 0)` is `-(1 + 3) = -4`. -/
example : generator 2 2 3 s10 s10 = -4 := by
  rw [generator_self]
  norm_num [infectionRate, recoveryRate, State.susceptible]

/-- At `(1, 1)` with `N = 2` no one is susceptible: the diagonal entry is the recovery rate
alone, `-3`. -/
example : generator 2 2 3 s11 s11 = -3 := by
  rw [generator_self]
  norm_num [infectionRate, recoveryRate, State.susceptible]

/-- The row of the absorbing state `(0, 1)` vanishes. -/
example (y : State 2) : generator 2 2 3 s01 y = 0 :=
  generator_of_infected_eq_zero rfl y

/-- For nonnegative rates the generator is a rate matrix. -/
example : IsRateMatrix (generator 2 2 3) := isRateMatrix_generator (by norm_num) (by norm_num)

/-- At an absorbing state the continuation cost is `c(x) / ρ`, as in the source's (6). -/
example (ρ : ℝ) (c φ : State 2 → ℝ) : continuationCost (generator 2 2 3) ρ c φ s00 = c s00 / ρ :=
  continuationCost_of_row_eq_zero (generator_of_infected_eq_zero rfl) ρ c φ

/-- The source's baseline parameters (Table 1) for a population of `N = 2`: `β₀ = 0.3`,
`β₁ = 0.15`, `γ₀ = γ₁ = 0.1`, `δ_E = 4` on states with infected members, `δ_L = 1200 / 63.7`,
`K_{01} = 2000`, `K_{10} = 0` and `ρ = 0.1 / 365`. -/
noncomputable def baseline : Params 2 where
  β m := if m = 0 then 3 / 10 else 15 / 100
  γ _ := 1 / 10
  β_pos m := by split_ifs <;> norm_num
  γ_pos _ := by norm_num
  δE x := if x.infected = 0 then 0 else 4
  δE_nonneg x := by split_ifs <;> norm_num
  δE_of_infected_eq_zero x hx := by simp [hx]
  δL := 1200 / 63.7
  δL_pos := by norm_num
  K m m' := if m = 0 ∧ m' = 1 then 2000 else 0
  K_nonneg m m' := by split_ifs <;> norm_num
  ρ := 0.1 / 365
  ρ_pos := by norm_num

/-- In lockdown at `(1, 0)`, the running cost is `δ_E · 1 + δ_L = 4 + 1200 / 63.7`. -/
example : baseline.cost 1 s10 = 4 + 1200 / 63.7 := by
  norm_num [Params.cost, baseline]

/-- Without lockdown at `(1, 1)`, the running cost is `δ_E · 1 = 4`. -/
example : baseline.cost 0 s11 = 4 := by
  norm_num [Params.cost, baseline]

/-- With no infected member and no lockdown, there is no running cost. -/
example : baseline.cost 0 s01 = 0 := by
  norm_num [Params.cost, baseline]

/-- The lockdown generator at `(1, 0)` infects at rate `β₁ · 1 · 1 / 2 = 0.075`. -/
example : baseline.generator 1 s10 s20 = 0.075 := by
  rw [Params.generator, generator_of_ne (by decide)]
  norm_num [jumpRate, infectionRate, State.susceptible, baseline]

/-- Each constant time is a stopping time of the natural filtration of the chain, so the infima
defining `F` and `V` run over a nonempty set. -/
example (x : State 2) (t : NNReal) :
    IsStoppingTime (pathFiltration (baseline.generator 1) x) (fun _ => (t : ℝ≥0∞)) :=
  isStoppingTime_const _ t

/-- Never stopping with no running cost costs nothing. -/
example (x : State 2) (g : State 2 → ℝ) :
    stoppedCost (baseline.isRateMatrix 0) baseline.ρ 0 g (fun _ => ∞) x = 0 := by
  simp [stoppedCost]

end DomainsTest.Biology.Epidemiology.LockdownOptimalStopping
