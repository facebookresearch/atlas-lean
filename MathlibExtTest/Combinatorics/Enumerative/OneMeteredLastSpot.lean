/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MeteredParkingOutcome
import MathlibExt.Combinatorics.Enumerative.OneMeteredParkingFunctions
import MathlibExt.Combinatorics.Enumerative.OneMeteredTwoCars
import Mathlib.Tactic.FinCases

/-! # Tests for equal last-spot counts in 1-metered parking -/

namespace MathlibExtTest.OneMeteredLastSpot

open MetaMathlibExt

private def lastSpotFamily (q : ℕ) : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter fun f => IsMeteredParkingFunction 1 f ∧
    (meteredOutcome 1 3 (List.ofFn fun i => (f i : ℕ))).getLast? = some (some q)

-- In zero-based spot 1, the last car can prefer 1 after a different preference,
-- or prefer 0 when both cars prefer 0. For spot 2, the corresponding options
-- are preferring 2 after a different preference, or both preferring 1.
private theorem lastSpotFamilies_eq :
    lastSpotFamily 1 = {![0, 1], ![2, 1], ![0, 0]} ∧
    lastSpotFamily 2 = {![0, 2], ![1, 2], ![1, 1]} := by
  constructor <;> ext f <;>
    simp only [lastSpotFamily, Finset.mem_filter, Finset.mem_univ, true_and,
      isMeteredParkingFunction_one_two_last_iff]
  all_goals
    have hf : f = ![f 0, f 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hf]
    generalize f 0 = a, f 1 = b
    fin_cases a <;> fin_cases b <;> decide

-- The first car takes the last spot, and the second cannot wrap around.
example : meteredOutcome 1 3 [2, 2] = [some 2, none] := by
  change meteredOutcome 1 3 ([2] ++ [2]) = _
  rw [meteredOutcome_append_singleton, meteredOutcome_singleton]
  decide

example : (lastSpotFamily 1).card = (lastSpotFamily 2).card :=
  one_metered_last_spot_card_eq (m := 2) (n := 3) (j := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide)

-- Compute both counts independently: the displayed family has three distinct
-- preferences, and one car can park at any of the three spots.
example : (lastSpotFamily 2).card = 3 ∧ meteredParkingCount 1 1 3 = 3 := by
  refine ⟨?_, (meteredParkingCount_one_recursion 3).1⟩
  rw [lastSpotFamilies_eq.2]
  decide

example : (lastSpotFamily 2).card = meteredParkingCount 1 1 3 :=
  one_metered_last_spot_n_card (m := 2) (n := 3) (by decide) (by decide)

end MathlibExtTest.OneMeteredLastSpot
