/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GijswijtBlockWordCurlingNumber

open MetaMathlibExt

-- Two copies of the first block of the second-order sequence have curling number two,
-- with the maximal exponent attained at the first block.
example : curlingNumber (gijswijtBlockWord 2 2 (fun _ => 2)) = 2 :=
  curlingNumber_blockWord_of_max (m := 1) (u := 2) (a := fun _ => 2) (by decide)
    (by decide) (fun _ _ _ => by decide) ⟨1, by decide, by decide, rfl⟩

-- Three copies of the first block of the third-order sequence have curling number
-- three, with the maximal exponent attained at the first block.
example : curlingNumber (gijswijtBlockWord 3 2 (fun _ => 3)) = 3 :=
  curlingNumber_blockWord_of_max (m := 2) (u := 2) (a := fun _ => 3) (by decide)
    (by decide) (fun _ _ _ => by decide) ⟨1, by decide, by decide, rfl⟩

-- The maximal exponent is attained at the second block: the word is two copies of
-- the second block followed by no copies of the first, and its curling number is two.
example :
    curlingNumber (gijswijtBlockWord 2 3 (fun i => if i = 2 then 2 else 0)) = 2 :=
  curlingNumber_blockWord_of_max (m := 1) (u := 3) (a := fun i => if i = 2 then 2 else 0)
    (by decide) (by decide) (by intro i _ _; split <;> omega)
    ⟨2, by decide, by decide, by simp⟩

-- Independently look for a repeated suffix in the two short words. The second
-- block is three 2s followed by 3 in order two, and four 3s followed by 4 in order three.
private def hasRepeatedSuffix (w : List Nat) (k : Nat) : Bool :=
  (List.range w.length).any fun i =>
    let p := i + 1
    decide (k * p ≤ w.length) &&
      ((List.replicate k (w.drop (w.length - p))).flatten == w.drop (w.length - k * p))

example : hasRepeatedSuffix [2, 2, 2, 3, 2] 2 = false ∧
    hasRepeatedSuffix [3, 3, 3, 3, 4, 3, 3] 2 = true ∧
    hasRepeatedSuffix [3, 3, 3, 3, 4, 3, 3] 3 = false := by decide +kernel

-- Include a nonzero second-block exponent, not just a run of first blocks.
example : curlingNumber (gijswijtBlockWord 2 3 (fun _ => 1)) = 1 := by
  apply le_antisymm
  · exact curlingNumber_blockWord_le (m := 1) (u := 3) (a := fun _ => 1)
      (by decide) (by decide) (fun _ _ _ => by decide) (by decide)
  · have h := curlingNumber_le_of_suffix (S := gijswijtBlockWord 2 3 (fun _ => 1))
      List.nil_suffix
    rwa [curlingNumber_nil] at h

example : curlingNumber (gijswijtBlockWord 3 3 (fun i => if i = 1 then 2 else 1)) < 3 := by
  have h := curlingNumber_blockWord_le (m := 2) (u := 3)
    (a := fun i => if i = 1 then 2 else 1) (by decide) (by decide)
    (by intro i _ _; split <;> omega) (by decide)
  exact Nat.lt_succ_of_le h
