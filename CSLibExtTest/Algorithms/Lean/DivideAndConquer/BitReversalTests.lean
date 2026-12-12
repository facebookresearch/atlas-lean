/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DivideAndConquer.BitReversal

/-! # Tests for recursive bit reversal -/

example : ([] : List Char).bitReverse = [] := by decide +kernel
example (x : Char) : [x].bitReverse = [x] := by
  rw [List.bitReverse.eq_def, ite_eq_left (by simp)]

-- Three splitting levels; distinct letters make every output position observable.
example : "navyplum".toList.bitReverse = "npvualym".toList := by decide +kernel

-- At odd length the first subsequence gets the unpaired last letter.
example : "quilt".toList.bitReverse = "qtiul".toList := by decide +kernel

-- Reversal of positions never requires a decidable equality on the letters.
example {α : Type*} (w : List α) (h : w.length = 32) : w.bitReverse.bitReverse = w :=
  List.bitReverse_bitReverse (n := 5) h
