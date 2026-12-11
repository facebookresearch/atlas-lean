/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.SimpleGraph.MixingBlockHitting
import Mathlib.Tactic

/-! # Median visits versus endpoints on a nontrivial lazy two-state walk -/

namespace MathlibExt.Combinatorics.MixingBlockHittingTest
open MixingBlockHitting SpectralExpander Finset Matrix Real
open scoped ENat

private def move (x : Bool) (d : Fin 4) := if d = 0 then !x else x
private theorem card_move (x y : Bool) :
    (univ.filter fun d ↦ move x d = y).card = if y = x then 3 else 1 := by
  cases x <;> cases y <;> decide

-- The uniform mass is stationary, and the difference between the two coordinates is
-- multiplied by 1/2. This is not a chain that jumps to uniform in one step.
private theorem spec : IsSpectralBound (transition move) (1/2) := by
  intro f hf
  rw [Fintype.sum_bool] at hf
  have he (i : Bool) : (transition move *ᵥ f) i = f i / 2 := by
    cases i <;> simp [mulVec, dotProduct, transition, card_move] <;> linarith
  simp only [dotProduct, he, Fintype.sum_bool]; linarith

example : hittingTime move ≤ ((4 * ⌈log 4 / (1/2)⌉₊ : ℕ) : ℕ∞) := by
  have hi : ∀ j, ∑ x, (univ.filter fun d ↦ move x d = j).card = Fintype.card (Fin 4) := by decide
  have h := hittingTime_le move hi (by norm_num) (by norm_num) spec
  norm_num at h ⊢; exact h

-- From false, the three labels (flip, flip, stay) visit true but finish back at false.
example : visits move true false [0,0,1] = true ∧
    ([0,0,1] : List (Fin 4)).foldl move false = false := by decide

-- Of 64 three-step label strings, 37 hit true, but only 28 end there. In particular
-- the visit probability already exceeds 1/2 while the endpoint probability is below it.
example : 1 - missProb move 3 false true = 37/64 ∧ endMass move 3 false true = 28/64 := by
  have hmiss : (univ.filter fun l : Fin 3 → Fin 4 ↦ ¬visits move true false (List.ofFn l)).card =
      27 := by decide
  have hend : (univ.filter fun l : Fin 3 → Fin 4 ↦ (List.ofFn l).foldl move false = true).card =
      28 := by decide
  have hm (l : Fin 3 → Fin 4) : (if visits move true false (List.ofFn l) then (0 : ℝ) else 1) =
      (if ¬visits move true false (List.ofFn l) then 1 else 0) := (ite_not ..).symm
  simp only [missProb, endMass, avg, hm, sum_boole, hmiss, hend]; norm_num

end MathlibExt.Combinatorics.MixingBlockHittingTest
