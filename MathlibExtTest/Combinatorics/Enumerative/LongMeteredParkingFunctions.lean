/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.LongMeteredParkingFunctions
import MathlibExt.Combinatorics.Enumerative.MeteredParkingOutcome

open MetaMathlibExt

-- The empty street and empty preference list satisfy both conditions for every meter.
example (t : ℕ) (f : Fin 0 → Fin 0) : IsMeteredParkingFunction t f := by
  rw [isMeteredParkingFunction_iff_none_notMem_meteredOutcome, List.ofFn_zero]
  have h : meteredOutcome t 0 [] = [] := by
    simpa only [List.take_zero] using meteredOutcome_take t 0 0 [] (by simp)
  simp [h]

-- At the threshold the second car is displaced and all three still park.
example : IsPartialParkingFunction 3 4 ![2, 2, 0] := by
  apply (isMeteredParkingFunction_iff_of_le (t := 2) (by decide) (by decide) _).1
  rw [isMeteredParkingFunction_iff_none_notMem_meteredOutcome]
  change none ∉ meteredOutcome 2 4 (([2] ++ [2]) ++ [0])
  rw [meteredOutcome_append_singleton, meteredOutcome_append_singleton 2 4 [2] 2,
    meteredOutcome_singleton]
  decide

-- With only two spots at or beyond the common preference, shortening the meter
-- by one lets the last car reuse the first car's spot.
example : IsMeteredParkingFunction 1 (![2, 2, 2] : Fin 3 → Fin 4) ∧
    ¬ IsMeteredParkingFunction 2 (![2, 2, 2] : Fin 3 → Fin 4) := by
  simp only [isMeteredParkingFunction_iff_none_notMem_meteredOutcome]
  change none ∉ meteredOutcome 1 4 (([2] ++ [2]) ++ [2]) ∧
    ¬ (none ∉ meteredOutcome 2 4 (([2] ++ [2]) ++ [2]))
  simp only [meteredOutcome_append_singleton, meteredOutcome_singleton]
  decide

-- With one spot the meter is zero, so the same spot is available to every arrival.
example : meteredOutcome 0 1 [0, 0, 0] = [some 0, some 0, some 0] := by
  change meteredOutcome 0 1 (([0] ++ [0]) ++ [0]) = _
  simp only [meteredOutcome_append_singleton, meteredOutcome_singleton]
  decide

private theorem two_spot_prefix : meteredOutcome 1 2 [0, 0] = [some 0, some 1] := by
  change meteredOutcome 1 2 ([0] ++ [0]) = _
  rw [meteredOutcome_append_singleton, meteredOutcome_singleton]
  decide

private theorem before_wrap :
    meteredOutcome 1 2 [0, 0, 0, 1] = [some 0, some 1, some 0, some 1] := by
  change meteredOutcome 1 2 ([0, 0, 0] ++ [1]) = _
  rw [meteredOutcome_append_singleton, meteredOutcome_one_two_ones]
  decide

-- The fifth car reuses spot zero; spot one is still occupied by the fourth car.
example : meteredOutcome 1 2 [0, 0, 0, 1, 0] = [some 0, some 1, some 0, some 1, some 0] ∧
    meteredOutcome 1 2 [0, 0, 0, 1, 1] = [some 0, some 1, some 0, some 1, none] := by
  change meteredOutcome 1 2 ([0, 0, 0, 1] ++ [0]) = _ ∧
    meteredOutcome 1 2 ([0, 0, 0, 1] ++ [1]) = _
  simp only [meteredOutcome_append_singleton, before_wrap]
  decide

-- A client can certify a parking function using just the first two outcomes and three bounds.
example : IsMeteredParkingFunction 1 (![0, 0, 0, 1, 0] : Fin 5 → Fin 2) := by
  apply (isMeteredParkingFunction_pred_iff (n := 2) (k := 3) (by decide) _).2
  constructor
  · rw [isParkingFunction_iff_card_filter_ge]
    intro i
    fin_cases i <;> decide
  · intro i
    change ∃ s, (meteredOutcome 1 2 [0, 0])[i.val % 2]? = some (some s) ∧
      ((![0, 0, 0, 1, 0] : Fin 5 → Fin 2) (Fin.natAdd 2 i) : ℕ) ≤ s
    rw [two_spot_prefix]
    fin_cases i
    · exact ⟨0, rfl, by decide⟩
    · exact ⟨1, rfl, by decide⟩
    · exact ⟨0, rfl, by decide⟩
