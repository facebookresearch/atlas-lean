/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

open MetaMathlibExt

-- This finite table starts at the first least-significant place and includes two shifted places.
private def weights : List ℕ := [1, 2, 4, 7, 13, 24, 44]

private def paddedValue (w : List ℕ) (j : ℕ) : ℕ :=
  (w.zipWith (· * ·) (weights.drop j)).sum

/-- Enumerate binary words starting in one, ruling out three adjacent ones. -/
private def firstColumn (width : ℕ) : List ℕ :=
  (List.range (2 ^ width)).filterMap fun mask =>
    let w := (List.range width).map fun i => mask / (2 ^ i) % 2
    if w.getD 0 0 = 1 ∧ (List.range width).all
        (fun i => w.getD i 0 + w.getD (i + 1) 0 + w.getD (i + 2) 0 < 3) then
      some (paddedValue w 0)
    else none

-- Count all smaller first-column values rather than relying on the row-number theorem.
example : 14 ∈ firstColumn 5 ∧ ((firstColumn 5).filter (· < 14)).length = 6 ∧
    21 ∈ firstColumn 5 ∧ ((firstColumn 5).filter (· < 21)).length = 9 := by decide

example :
    (List.range 3).map (paddedValue [1, 0, 0, 0, 1]) = [14, 26, 48] ∧
      (List.range 3).map (paddedValue [1, 0, 0, 1, 1]) = [21, 39, 72] := by decide

example : Nat.ModEq 2 7 1 ∧ Nat.ModEq 3 10 1 ∧ ¬ Nat.ModEq 2 6 1 ∧
    ¬ Nat.ModEq 3 9 1 := by decide

example (S : ℤ → ℤ) (hS : IsExtraTrib S) (hn : ∀ k, (2 : ℤ) ∣ S k) (k₀ : ℤ)
    (hw : IsTribonacciRepr [1, 0, 0, 0, 1] (Nat.nth (fun m => 0 < m ∧
      ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1) 6))
    (hrow : ∀ j : ℕ, S (k₀ + j) = tribonacciValue (List.replicate j 0 ++ [1, 0, 0, 0, 1])) :
    Nat.ModEq 2 (6 + 1) 1 :=
  extraTrib_row_number_modEq_one S hS 2 hn 6 [1, 0, 0, 0, 1] hw k₀ hrow
