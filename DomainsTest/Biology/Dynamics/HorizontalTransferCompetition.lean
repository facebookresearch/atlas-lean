/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.HorizontalTransferCompetition

import Mathlib.Tactic.NormNum

/-!
# Tests for two-trait competition with horizontal transfer

A two-trait instance on `Bool` with unit growth rates and competition satisfies the hypotheses of
the three theorems, and, with symmetric transfer, every point of the open segment
`n^x + n^y = 1` is an interior equilibrium: the infinite alternative of `interior_equilibria`
occurs.
-/

@[expose] public section

open Domains.Biology.Dynamics.HorizontalTransferCompetition

namespace DomainsTest.Biology.Dynamics.HorizontalTransferCompetition

/-- With unit growth rates and competition and no transfer, the boundary equilibria are
`(0, 0)`, `(1, 0)` and `(0, 1)`, and the invasion fitness at `(1, 0)` is `0`. -/
example : (∀ z : Fin 2 → ℝ, (z 0 = 0 ∨ z 1 = 0) →
      (field (fun _ : Bool => 1) (fun _ _ => 1) (fun _ _ => 0) 1 0 true false z = 0 ↔
        z = ![0, 0] ∨ z = ![1 / 1, 0] ∨ z = ![0, 1 / 1])) := by
  have h := boundary_equilibria (r := fun _ : Bool => (1 : ℝ)) (C := fun _ _ => 1)
    (τ := fun _ _ => 0) (x := true) (y := false) (β := 1) (μ := 0) one_pos one_pos one_pos one_pos
    zero_le_one le_rfl (by norm_num)
  exact h.1

/-- With symmetric transfer, every state `(p, 1 - p)` with `0 < p < 1` is an equilibrium. -/
theorem field_neutral (β μ p : ℝ) :
    field (fun _ : Bool => 1) (fun _ _ => 1) (fun _ _ => 2) β μ true false ![p, 1 - p] = 0 := by
  funext i
  fin_cases i <;> simp [field]

/-- The set of interior equilibria of the neutral instance is infinite, for each form of transfer;
this is the second alternative of `interior_equilibria`. -/
example (β μ : ℝ) :
    {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧
      field (fun _ : Bool => 1) (fun _ _ => 1) (fun _ _ => 2) β μ true false z = 0}.Infinite := by
  have hinj : Set.InjOn (fun p : ℝ => ![p, 1 - p]) (Set.Ioo 0 1) := by
    intro p _ q _ h
    simpa using congrFun h 0
  refine Set.Infinite.mono ?_ ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image hinj)
  rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
  exact ⟨by simpa using hp0, by simpa using hp1, field_neutral β μ p⟩

/-- For Beddington–DeAngelis transfer with unit parameters, the interior equilibria are at most
three or infinitely many. -/
example (τ : Bool → Bool → ℝ) :
    let E := {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧
      field (fun _ : Bool => 1) (fun _ _ => 1) τ 1 1 true false z = 0}
    E.encard ≤ 3 ∨ E.Infinite :=
  (interior_equilibria (r := fun _ : Bool => (1 : ℝ)) (C := fun _ _ => 1) (τ := τ) (x := true)
    (y := false) one_pos one_pos one_pos one_pos one_pos one_pos zero_le_one zero_le_one
    (by norm_num)).1 one_pos one_pos

/-- The Dulac divergence at `(1, 1)` of the unit instance is `-2`. -/
example (τ : Bool → Bool → ℝ) :
    deriv (fun s => field (fun _ : Bool => 1) (fun _ _ => 1) τ 1 1 true false ![s, 1] 0 / (s * 1))
        1 +
      deriv (fun t => field (fun _ : Bool => 1) (fun _ _ => 1) τ 1 1 true false ![1, t] 1 /
        (1 * t)) 1 = -2 := by
  rw [(dulac_divergence (r := fun _ : Bool => (1 : ℝ)) (C := fun _ _ => 1) (τ := τ) (x := true)
    (y := false) one_pos one_pos (by norm_num) one_pos one_pos).1]
  norm_num

end DomainsTest.Biology.Dynamics.HorizontalTransferCompetition
