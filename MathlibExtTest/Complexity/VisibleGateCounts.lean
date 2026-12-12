/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.VisibleGateCounts

open ComplexityTheory.VisibleCounts Finset

private def gates : Fin 3 → List (Fin 3 × Fin 1 × Bool) :=
  ![[(1, 0, true), (2, 0, true)], [(1, 0, true), (2, 0, true)], [(0, 0, false)]]

private theorem small (a : Fin 3) : (gates a).length < 3 := by revert a; decide
private def x (b : Bool) (i : Fin 3) (_ : Fin 1) := if i = 0 then true else b

#guard owner (gates 0) (small 0) = 0
#guard owner (gates 2) (small 2) = 1
#guard (message gates small 0 (fun i ↦ x true i)).toNat = 2
#guard (message gates small 1 (fun i ↦ x true i)).toNat = 0
private def wireWidth {w : ℕ} (_ : BitVec w) := w
#guard wireWidth (message gates small 2 (fun i ↦ x true i)) = 0

-- All counts are even in both runs, but a symmetric threshold distinguishes totals 0 and 2.
private def total (b : Bool) := ∑ j, (message gates small j (fun i ↦ x b i)).toNat
#guard total true = 2 && total false = 0
#guard (total true % 2 = total false % 2) && decide (2 ≤ total true) && !decide (2 ≤ total false)

example (input : Fin 3 → Fin 1 → Bool) :
    decide (2 ≤ ∑ j, (message gates small j (fun i ↦ input i)).toNat) =
      decide (2 ≤ (univ.filter (fun a ↦
        (gates a).all (fun l ↦ input l.1 l.2.1 == l.2.2))).card) :=
  (protocol gates small input (fun count ↦ decide (2 ≤ count))).1
