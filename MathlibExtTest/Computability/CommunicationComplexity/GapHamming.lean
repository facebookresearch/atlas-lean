/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.GapHamming

/-! # Tests for the Gap-Hamming Distance promise problem -/

open MathlibExt.Computability.CommunicationComplexity.GapHammingWanted

-- With `n = 4` and gap `g = 1`, inputs at Hamming distance `4 ≥ 4/2 + 1` are answered `true`.
example : (gapHamming 4 1 one_pos).1 (fun _ => false) (fun _ => true) = some true := by
  refine ((gapHamming 4 1 one_pos).2 _ _).1.mpr ?_
  have hd : hammingDist (fun _ : Fin 4 => false) (fun _ : Fin 4 => true) = 4 := by decide
  rw [hd]
  norm_num

-- Equal inputs, at distance `0 ≤ 4/2 - 1`, are answered `false`.
example (x : Fin 4 → Bool) : (gapHamming 4 1 one_pos).1 x x = some false := by
  refine ((gapHamming 4 1 one_pos).2 x x).2.mpr ?_
  rw [hammingDist_self]
  norm_num

-- Inputs at distance `2`, strictly between the thresholds `1` and `3`, are outside the promise.
example :
    (gapHamming 4 1 one_pos).1 (fun _ => false) (fun i => decide (i.val < 2)) = none := by
  have hd : hammingDist (fun _ : Fin 4 => false) (fun i : Fin 4 => decide (i.val < 2)) = 2 := by
    decide
  have h := (gapHamming 4 1 one_pos).2 (fun _ => false) (fun i => decide (i.val < 2))
  rw [hd] at h
  cases hv : (gapHamming 4 1 one_pos).1 (fun _ => false) (fun i => decide (i.val < 2)) with
  | none => rfl
  | some b =>
    cases b
    · have := h.2.mp hv
      norm_num at this
    · have := h.1.mp hv
      norm_num at this
