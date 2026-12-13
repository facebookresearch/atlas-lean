/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReplacementOnRepeatHoldSwitch
import Mathlib.Tactic

-- Start from eight red and six blue tickets. For either starting
-- color run, discard the actual first ticket of a run, then draw
-- within-run repeats with replacement. This counts the same four
-- run starts in all traces; their repeat positions differ.
private def pathOdds (red blue : ℕ) : Bool → List ℕ → ℚ
  | _, [] => 1
  | start, k::ks =>
    let a := if start then red else blue
    let b := if start then blue else red
    (a:ℚ)/(a+b)*(((a-1:ℕ):ℚ)/(a+b-1:ℕ))^k*
      (if start then pathOdds (red-1) blue false ks else pathOdds red (blue-1) true ks)

example :
    let word := fun n i : ℕ => pathOdds 8 6 true [i,0,n-i,0]+pathOdds 8 6 false [i,0,n-i,0]
    word 3 3>word 3 0 ∧ word 4 4<word 4 0 ∧
      (∀ i : Fin 3,word 4 (i.val+1)<word 4 0) := by
  intro word; refine ⟨?_,?_,?_⟩
  · norm_num [word,pathOdds]
  · norm_num [word,pathOdds]
  · intro i; fin_cases i <;> norm_num [word,pathOdds]
