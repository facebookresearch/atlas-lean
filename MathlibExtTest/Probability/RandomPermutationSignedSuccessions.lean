/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomPermutationSignedSuccessions
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fin.Tuple.Basic

/-! # All signed succession counts for six labels -/

open Finset Equiv MathlibExt.Probability.RandomPermutationSignedSuccessions
namespace MathlibExtTest.RandomPermutationSignedSuccessions

-- Inserting the new largest label into each possible gap gives every order once.
private def insertions (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

private def enumerate : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (enumerate n).flatMap (insertions n)

private def orders := enumerate 6

example : orders.length = 720 := by decide +kernel

-- Sign changes in a selected-edge word.
example : changes [true, true, false, true] = 2 ∧ changes [] = 0 := by decide

private theorem all_orders : orders.toFinset.card = 720 ∧
    orders.all (fun w ↦ w.length == 6 && (List.range 6).all w.contains) = true := by
  decide +kernel

-- Inspect successive positions in the one-line word, independently of the production
-- definition using the inverse permutation. The last entry has no successor position.
private def marks (w : List ℕ) (up : Bool) := (w.zip w.tail).filterMap (fun (x, y) ↦
  if up then (if x + 1 = y then some x else none) else (if y + 1 = x then some y else none))

private def cell (a b : ℕ) := orders.countP (fun w ↦
  (marks w true).length == a && (marks w false).length == b)

example : (List.range 6).map (fun a ↦ (List.range 6).map (cell a)) =
    [[90, 115, 72, 26, 5, 1], [115, 112, 34, 4, 0, 0], [72, 34, 4, 0, 0, 0],
     [26, 4, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]] := by decide +kernel

private def together (j : ℕ) := orders.countP (fun w ↦
  let s := marks w true ++ marks w false
  s.contains 0 && s.contains j)

-- One two-edge run can be reversed only as a whole; two separated runs reverse independently.
example : together 1 = 48 ∧ together 3 = 96 := by decide +kernel

-- Evaluate the general block count independently of the word census.
example : Nat.card {π : Perm (Fin 6) // ({0, 1} : Finset (Fin 5)) ⊆ bonds π true ∪ bonds π false} =
    48 := by rw [unsigned_completions]; decide +kernel

example : Nat.card {π : Perm (Fin 6) // ({0, 3} : Finset (Fin 5)) ⊆ bonds π true ∪ bonds π false} =
    96 := by rw [unsigned_completions]; decide +kernel

example : bonds (Equiv.refl (Fin 6)) true = univ ∧ bonds (Equiv.refl (Fin 6)) false = ∅ := by
  decide +kernel

-- The permutation 1,3,0,2 has no successions of either sign and satisfies the base king predicate.
private def sample : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 1

example : MetaMathlibExt.IsKingPerm sample := by rw [king_iff]; decide +kernel

-- Opposite signs on the two edges incident to the middle value are impossible.
private def clash (i : Fin 2) : Option Bool := some (decide (i = 0))

example : Nat.card {π : Perm (Fin 3) // ∀ i b, clash i = some b → i ∈ bonds π b} = 0 := by
  rw [signed_completions, ite_eq_right]
  intro h
  have bad := h 0 1 (by decide) true false (by decide) (by decide)
  contradiction

end MathlibExtTest.RandomPermutationSignedSuccessions
