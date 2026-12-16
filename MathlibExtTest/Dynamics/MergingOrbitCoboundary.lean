/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.MergingOrbitCoboundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Dynamics

open MathlibExt.Dynamics

private def collapse (_ : Option Bool) : Option Bool := none

private noncomputable def gain : Option Bool → ℝ
  | none => 0
  | some true => 3
  | some false => -3

-- Each single path passes the bound coming from a transfer in [-2,2].
example (x : Option Bool) (n : ℕ) : |birkhoffSum collapse gain n x| ≤ 4 := by
  have hz (k : ℕ) : birkhoffSum collapse gain k none = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [birkhoffSum_succ_apply']; simpa [collapse, gain] using ih
  cases n with
  | zero => norm_num
  | succ n =>
    rw [birkhoffSum_succ_apply', show collapse x = none from rfl, hz, add_zero]
    rcases x with _ | (_ | _) <;> norm_num [gain]

-- Comparing the two branches gives a sharp uniform error threshold of one.
example (ε : ℝ) (he : 0 ≤ ε) :
    (∃ u : Option Bool → ℝ, (∀ x, -2 ≤ u x ∧ u x ≤ 2) ∧
      ∀ x, gain x - ε ≤ u x - u (collapse x) ∧ u x - u (collapse x) ≤ gain x + ε) ↔
    1 ≤ ε := by
  constructor
  · intro h
    have cut := (exists_transfer_iff_merging_orbits collapse (fun x => gain x - ε)
      (fun x => gain x + ε) (fun _ => -2) (fun _ => 2) (by intro x; linarith)).mp h
      (some true) (some false) 1 1 rfl
    rw [birkhoffSum_one_apply, birkhoffSum_one_apply] at cut
    change 3 - ε - (-3 + ε) ≤ 2 - -2 at cut
    linarith
  · intro h
    let u : Option Bool → ℝ := fun x => gain x * (2 / 3)
    refine ⟨u, ?_, ?_⟩
    · rintro (_ | (_ | _)) <;> norm_num [u, gain]
    · rintro (_ | (_ | _)) <;> constructor <;> norm_num [u, gain, collapse] <;> linarith

end MathlibExtTest.Dynamics
