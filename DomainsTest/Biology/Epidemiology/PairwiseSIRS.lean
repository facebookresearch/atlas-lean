/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PairwiseSIRS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the pairwise SIRS model

The disease-free state as an equilibrium in the state space; concrete values of the coordinate
maps and of the next-generation matrices; and the point `(1/2, 1/2, n/2, 0, 0)` of the source's
region `Ω` at which the vector field leaves `Ω` for `ε > 0`, which the added constraint
`[RR] ≥ 0` of `stateSpace` excludes.
-/

namespace DomainsTest.Biology.Epidemiology.PairwiseSIRS

open Domains.Biology.Epidemiology.PairwiseSIRS

/-- The disease-free state is an equilibrium in the state space. -/
example (n : ℕ) (β γ ε : ℝ) : field n β γ ε (dfe n) = 0 ∧ dfe n ∈ stateSpace n :=
  ⟨field_dfe n β γ ε, dfe_mem_stateSpace n⟩

/-- The value of the vector field at a concrete state. -/
example :
    field 3 1 1 1 ![1 / 2, 1 / 4, 1, 1 / 2, 1 / 4] = ![-1 / 4, 1 / 4, -4 / 3, -2 / 3, 7 / 6] := by
  ext i
  fin_cases i <;> norm_num [field]

/-- Infected and uninfected coordinates of the disease-free state, and back. -/
example :
    toCoords 3 (dfe 3) = Sum.elim ![0, 0, 0] ![1, 3] ∧ ofCoords 3 (toCoords 3 (dfe 3)) = dfe 3 := by
  refine ⟨?_, ofCoords_toCoords (by norm_num) _⟩
  ext i
  rcases i with i | i <;> fin_cases i <;> simp [toCoords, dfe]

/-- The next-generation matrices for `n = 4`, `β = 1`, `γ = 2`, `ε = 3`. -/
example :
    ngmF 4 1 = !![3, 0, 0; 0, 0, 0; 0, 0, 0] ∧ ngmV 1 2 3 = !![3, 0, -3; -1, 4, 0; 0, -4, 5] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [ngmF, ngmV]

/-- **The source's region `Ω` is not forward invariant for `ε > 0`.** The state
`(1/2, 1/2, n/2, 0, 0)` lies in `Ω` with `n[S] - [SS] - [SI] = 0`, but the vector field gives
`(n[S] - [SS] - [SI])' = -εn/2 < 0` there, so every solution through it leaves `Ω` at once. The
state violates `[RR] ≥ 0`, so it is not in the state space. -/
example (n : ℕ) (hn : 0 < n) (β γ ε : ℝ) (hε : 0 < ε) :
    let p : Fin 5 → ℝ := ![1 / 2, 1 / 2, n / 2, 0, 0]
    p ∈ omega n ∧ p ∉ stateSpace n ∧ n * p 0 - p 2 - p 3 = 0 ∧
      n * field n β γ ε p 0 - field n β γ ε p 2 - field n β γ ε p 3 = -(ε * n / 2) ∧
      n * field n β γ ε p 0 - field n β γ ε p 2 - field n β γ ε p 3 < 0 := by
  intro p
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hval : n * field n β γ ε p 0 - field n β γ ε p 2 - field n β γ ε p 3 = -(ε * n / 2) := by
    simp [p, field]
    ring
  refine ⟨⟨fun i => ?_, ?_, ?_, ?_⟩, ?_, ?_, hval, ?_⟩
  · fin_cases i <;> simp [p]
    positivity
  · norm_num [p]
  · simp [p]; linarith
  · simp [p]
  · rintro ⟨-, h⟩
    simp [p] at h
    linarith
  · simp [p]; ring
  · rw [hval]
    have : 0 < ε * n / 2 := by positivity
    linarith

end DomainsTest.Biology.Epidemiology.PairwiseSIRS
