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

The disease-free state as an equilibrium in the state space; concrete values of the vector field,
the coordinate maps and the transmission and transition matrices; the state
`(1/2, 1/2, n/2, 0, 0)` of the source's region `Δ`, which lies outside the state space and at
which `n[S] - [SS] - [SI]` decreases for `ε > 0`; the failure of forward invariance of `Δ`, with
its witness, and the forward invariance of the state space, also through the well-posedness
theorem; uniqueness of the solution in the state space from the disease-free state; and the edge
reproduction number and the zero-waning threshold at concrete parameters.
-/

namespace DomainsTest.Biology.Epidemiology.PairwiseSIRS

open Domains.Biology.Epidemiology.PairwiseSIRS MathlibExt.Analysis.ODE Set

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

/-- The transmission and transition matrices for `n = 4`, `β = 1`, `γ = 2`, `ε = 3`. -/
example :
    ngmF 4 1 = !![3, 0, 0; 0, 0, 0; 0, 0, 0] ∧ ngmV 1 2 3 = !![3, 0, -3; -1, 4, 0; 0, -4, 5] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [ngmF, ngmV]

/-- The transmission matrix is defined for all `n` and `β`: for `n = 0` and `β = 1` its first
entry is `-1`. -/
example : ngmF 0 1 0 0 = -1 := by simp [ngmF]

/-- For `n > 0` and `ε > 0`, at the state `(1/2, 1/2, n/2, 0, 0)` of the source's region `Δ`,
`n[S] - [SS] - [SI] = 0` and the vector field gives it the derivative `-εn/2 < 0`; the state
violates `[RR] ≥ 0`, so it is not in the state space. -/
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

/-- For `n = 3` and `β, γ ≥ 0`: with `ε = 1`, `Δ` is not forward invariant and the state space
is; with `ε = 0`, `Δ` is forward invariant. -/
example (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ¬ IsForwardInvariant (field 3 β γ 1) (omega 3) ∧
      IsForwardInvariant (field 3 β γ 1) (stateSpace 3) ∧
      IsForwardInvariant (field 3 β γ 0) (omega 3) :=
  ⟨not_isForwardInvariant_omega (by norm_num) β γ one_pos,
    isForwardInvariant_stateSpace (by norm_num) hβ hγ zero_le_one,
    isForwardInvariant_omega_zero (by norm_num) hβ hγ⟩

/-- No solution from `(1/2, 1/2, 3/2, 0, 0)` stays in `Δ` for `n = 3`, `ε = 1`. -/
example (β γ : ℝ) {φ : ℝ → Fin 5 → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ => field 3 β γ 1) (Ici 0))
    (hφ0 : φ 0 = ![1 / 2, 1 / 2, ((3 : ℕ) : ℝ) / 2, 0, 0]) : ¬ ∀ t, 0 ≤ t → φ t ∈ omega 3 :=
  (not_forall_mem_omega (by norm_num) β γ one_pos hφ hφ0).2

/-- For `n = 3`, `β ≥ 0` and `γ > 0`, the well-posedness theorem gives forward invariance of the
state space with `ε = 2`. -/
example (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    IsForwardInvariant (field 3 β γ 2) (stateSpace 3) :=
  ((wellPosed (by norm_num) hβ hγ).2.2.1 2 (by norm_num)).1

/-- A solution in the state space that starts at the disease-free state stays there (uniqueness
from the Lipschitz bound and Grönwall's inequality). -/
example (n : ℕ) (β γ ε : ℝ) {x : ℝ → Fin 5 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field n β γ ε) (Ici 0))
    (hxK : ∀ t, 0 ≤ t → x t ∈ stateSpace n) (h0 : x 0 = dfe n) (t : ℝ) (ht : 0 ≤ t) :
    x t = dfe n := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_field n β γ ε
  have hc : IsIntegralCurveOn (fun _ : ℝ => dfe n) (fun _ => field n β γ ε) (Ici 0) :=
    fun s _ => by
      simpa only [field_dfe] using hasDerivWithinAt_const s (Ici (0 : ℝ)) (dfe n)
  have := dist_shift_le (hL.mono (stateSpace_subset_omega n)) hx hxK hc
    (fun _ _ => dfe_mem_stateSpace n) le_rfl ht
  rw [zero_add, h0, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

open MathlibExt.Biology.Epidemiology in
/-- The edge reproduction number for `n = 3`, `β = 1`, `γ = 1/2`, `ε = 1/10` is `3/2`. -/
example : NextGenerationMatrix.R0 (ngmF 3 1) (ngmV 1 (1 / 2) (1 / 10)) = 3 / 2 := by
  rw [R0_ngm (by norm_num) zero_le_one (by norm_num) (by norm_num)]
  norm_num

open MathlibExt.Biology.Epidemiology in
/-- For `n = 3`, `β = 1` and `γ = 1/2`, `β(n - 2) = 1 > γ`, so at zero waning the infected block
`F - V_0` has an eigenvalue with positive real part, and `F - V_0` is not Hurwitz. -/
example : (∃ μ ∈ spectrum ℂ ((ngmF 3 1 - ngmV 1 (1 / 2) 0).map (algebraMap ℝ ℂ)), 0 < μ.re) ∧
    ¬ (ngmF 3 1 - ngmV 1 (1 / 2) 0).IsHurwitz := by
  obtain ⟨-, ⟨-, -, hH, hP⟩, -⟩ := thresholds (n := 3) (by norm_num) (β := 1) (γ := 1 / 2)
    zero_le_one (by norm_num)
  refine ⟨hP.2 (by norm_num), fun h => ?_⟩
  have := hH.1 h
  norm_num at this

end DomainsTest.Biology.Epidemiology.PairwiseSIRS
