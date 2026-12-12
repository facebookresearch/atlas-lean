/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TribonacciWordDigits

/-! # Four adjacent letters read from their low digits -/

open InfiniteWord MetaMathlibExt

-- A zero separating the two low bits from the higher digits prevents a carry or forbidden 111.
private lemma low_bits {w : List ℕ} {m : ℕ} (hw : IsTribonacciRepr w m) {a b : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) : IsTribonacciRepr (a :: b :: 0 :: w)
      (tribonacciValue (0 :: 0 :: 0 :: w) + (a + 2 * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [hw.1, ha, hb] using hw.1
  · simpa [List.infix_cons_iff, List.cons_prefix_cons] using hw.2.1
  · simp [tribonacciValue, Finset.sum_range_succ', show tribonacci 3 = 1 by decide,
      show tribonacci 4 = 2 by decide, Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]

-- Every such base address starts an entire abac block, not just a letter of one chosen kind.
private lemma abac {m : ℕ} {w : List ℕ} (hw : IsTribonacciRepr w m) :
    let u := tribonacciValue (0 :: 0 :: 0 :: w)
    (tribonacciWord u, tribonacciWord (u + 1), tribonacciWord (u + 2), tribonacciWord (u + 3)) =
      (.a, .b, .a, .c) := by
  intro u
  have read (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :=
    tribonacciWord_eq_of_isTribonacciRepr _ _ (low_bits hw ha hb)
  exact Prod.ext (read 0 0 (by decide) (by decide)) <| Prod.ext (read 1 0 (by decide) (by decide))
    (Prod.ext (read 0 1 (by decide) (by decide)) (read 1 1 (by decide) (by decide)))

example : (tribonacciWord 7822, tribonacciWord 7823, tribonacciWord 7824, tribonacciWord 7825) =
    (.a, .b, .a, .c) := by
  let w := [1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1]
  have hw : IsTribonacciRepr w (tribonacciValue w) := ⟨by decide, by decide, rfl⟩
  have addr : tribonacciValue (0 :: 0 :: 0 :: w) = 7822 := by decide
  simpa only [addr] using abac hw
