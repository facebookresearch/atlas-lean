/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.FiniteStableImage

open Function

private def descend : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | _ + 2 => 1

private theorem covers (x : ℕ) : descend^[1] x ∈ ({0, 1} : Finset ℕ) := by
  change descend x ∈ ({0, 1} : Finset ℕ)
  cases x with
  | zero => simp [descend]
  | succ x => cases x <;> simp [descend]

-- The carrier is infinite; only the one-step image needs a finite cover.
example : Set.range (descend^[3]) = periodicPts descend :=
  range_iterate_eq_periodicPts_of_finiteRange descend 1 {0, 1} covers (m := 2) (by decide)

example : (⋂ n : ℕ, Set.range (descend^[n])) = periodicPts descend :=
  iInter_range_iterate_eq_periodicPts_of_finiteRange descend 1 {0, 1} covers

private theorem fixesZero (n : ℕ) : descend^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih]; rfl

-- A state can be in the finite image without already being periodic.
example : 1 ∈ Set.range (descend^[1]) ∧ 1 ∉ periodicPts descend := by
  refine ⟨⟨2, rfl⟩, ?_⟩
  intro periodic
  obtain ⟨p, hp, returns⟩ := mem_periodicPts.mp periodic
  cases p with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ p =>
    change descend^[p.succ] 1 = 1 at returns
    rw [iterate_succ_apply] at returns
    change descend^[p] 0 = 1 at returns
    rw [fixesZero] at returns
    exact Nat.zero_ne_one returns
