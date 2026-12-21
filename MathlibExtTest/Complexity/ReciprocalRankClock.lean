/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.ReciprocalRankClock

open ComplexityTheory.ReciprocalClock Finset Filter

-- At width six the cap is eight. Oversized quotients get ordinary time, not the maximum.
#guard time 6 0 = 6 && time 6 6 = 6
#guard time 6 7 = 48 && time 6 8 = 42
#guard time 6 63 = 6
#guard (univ.filter (fun x : Fin 64 ↦ time 6 x = 12)).card = 11
#guard (univ.filter (fun x : Fin 64 ↦ time 6 x = 48)).card = 1
#guard (univ.filter (fun x : Fin 64 ↦ 36 < time 6 x)).card = 2
#guard (univ.filter (fun x : Fin 256 ↦ 64 < time 8 x)).card = 13
#guard (∑ x : Fin 64, time 6 x) = 738

example : (univ.filter (fun x : Fin 32 ↦ time 5 x = 25)).card = 32 / 5 - 32 / 6 :=
  tier_count (by decide : 0 < 5) (by decide : 2 ≤ 5) (Nat.le_sqrt.mpr (by decide))

-- The same clock has finite square-root moment, but weighting the quadratic-cutoff timeouts
-- by the sixth power of length makes their mass nonsummable.
example : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) * (n + 1))) *
    ((∑ x : Fin (2 ^ n), Real.sqrt (time n x)) / (2 : ℝ) ^ n) / n) := finite_moment

example : ¬ Summable (fun n : ℕ ↦ (1 / ((n : ℝ) * (n + 1))) * (n : ℝ) ^ 6 *
    ((univ.filter (fun x : Fin (2 ^ n) ↦ n ^ 2 < time n x)).card / (2 : ℝ) ^ n)) :=
  unavoidable_timeouts (fun n ↦ n ^ 2) 1 2 (Eventually.of_forall (fun n ↦ by simp))
