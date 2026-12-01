/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.Enumerative.KBoxPathsReturnsMeanVariance

/-! Tests for the count of $k$-box paths and the mean and variance of their number of returns. -/

open MetaMathlibExt SkewDyckStep

namespace MathlibExtTest.KBoxPathsReturnsMeanVariance

-- At size one there is a single path, with one return.
example : (kBoxPaths 1 1).card = 1 ∧ ∑ w ∈ kBoxPaths 1 1, skewReturns w = 1 := by
  decide +kernel

-- The mean and variance at size one: mean `1`, variance `0`.
example : (∑ w ∈ kBoxPaths 1 1, (skewReturns w : ℚ)) / (kBoxPaths 1 1).card = 1 ∧
    (∑ w ∈ kBoxPaths 1 1, (skewReturns w : ℚ) ^ 2) / (kBoxPaths 1 1).card -
      ((∑ w ∈ kBoxPaths 1 1, (skewReturns w : ℚ)) / (kBoxPaths 1 1).card) ^ 2 = 0 := by
  have h := kBoxPaths_returns_mean_variance (k := 1) (n := 1) le_rfl le_rfl
  constructor
  · rw [h.1]
    norm_num
  · rw [h.2]
    norm_num

-- The mean and variance at size two: mean `3 / 2`, variance `1 / 4`.
example : (∑ w ∈ kBoxPaths 1 2, (skewReturns w : ℚ)) / (kBoxPaths 1 2).card = 3 / 2 ∧
    (∑ w ∈ kBoxPaths 1 2, (skewReturns w : ℚ) ^ 2) / (kBoxPaths 1 2).card -
      ((∑ w ∈ kBoxPaths 1 2, (skewReturns w : ℚ)) / (kBoxPaths 1 2).card) ^ 2 =
      1 / 4 := by
  have h := kBoxPaths_returns_mean_variance (k := 1) (n := 2) le_rfl (by decide)
  constructor
  · rw [h.1]
    norm_num
  · rw [h.2]
    norm_num

-- The augmented Dyck generating function satisfies the Fuss–Catalan equation.
example : augmentedKDyckGF 2 =
    1 + PowerSeries.X * augmentedKDyckGF 2 ^ 3 :=
  augmentedKDyckGF_eq (k := 1) le_rfl

-- An independent size-two count. Contract the two disjoint `U D^k L` factors to
-- blocks. The remaining letters are `2k+1` up steps and one down or left step.
-- Here 0 means U, 1 means D, and 2 means L; the calculation uses only lists of naturals.
private def placeTwoBoxes (k : ℕ) : ℕ → ℕ → ℕ → Bool → List (List ℕ)
  | 0, u, b, d => if u == 0 && b == 0 && !d then [[]] else []
  | f + 1, u, b, d =>
    (if u == 0 then [] else (placeTwoBoxes k f (u - 1) b d).map (0 :: ·)) ++
    (if b == 0 then [] else
      (placeTwoBoxes k f u (b - 1) d).map ((0 :: List.replicate k 1 ++ [2]) ++ ·)) ++
    (if d then (placeTwoBoxes k f u b false).flatMap (fun w ↦ [1 :: w, 2 :: w]) else [])

private def validSteps (w : List ℕ) : Bool :=
  (w.zip w.tail).all (fun p ↦ p != (0, 2) && p != (2, 0)) &&
  (List.range (w.length + 1)).all (fun i ↦
    let pref := w.take i
    decide (pref.count 1 + pref.count 2 ≤ pref.count 0))

private def sizeTwoCount (k : ℕ) : ℕ :=
  ((placeTwoBoxes k (2 * k + 4) (2 * k + 1) 2 true).filter validSteps).eraseDups.length

private theorem sizeTwoCounts : sizeTwoCount 1 = 2 ∧ sizeTwoCount 2 = 3 := by
  decide +kernel

-- The boundary count uses the existing singleton result, not the new formula.
example : (kBoxPaths 1 1).card = 1 := by
  rw [kBoxPaths_one_one, Finset.card_singleton]

-- Normalize only the arithmetic, with the path count as an opaque parameter.
private theorem sizeTwoFirst {c : ℕ}
    (h : ((1 + 2) * 2 - 1) * c = ((1 + 2) * 2 - 1).choose 2) :
    c = sizeTwoCount 1 := by
  change 5 * c = 10 at h
  rw [sizeTwoCounts.1]
  omega

private theorem sizeTwoSecond {c : ℕ}
    (h : (2 - 1) * c = (2 + 1) * ((2 + 2) * 2 - 2).choose (2 - 2)) :
    c = sizeTwoCount 2 := by
  change 1 * c = 3 at h
  rw [sizeTwoCounts.2]
  omega

-- Both public formulas agree with the independent enumeration.
example : (kBoxPaths 1 2).card = sizeTwoCount 1 :=
  sizeTwoFirst (card_kBoxPaths (k := 1) (n := 2) (by decide) (by decide)).1

example : (kBoxPaths 2 2).card = sizeTwoCount 2 :=
  sizeTwoSecond ((card_kBoxPaths (k := 2) (n := 2) (by decide) (by decide)).2 (by decide))

end MathlibExtTest.KBoxPathsReturnsMeanVariance
