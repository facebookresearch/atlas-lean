/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisionFreeCyclicBinomialRecurrences

open Polynomial

example :
    let x := AdjoinRoot.root (X ^ 3 - 1 : (ZMod 4)[X])
    (x + 2) ^ 6 ≠ x ^ 6 + 2 := by
  obtain ⟨f, I, R, H⟩ :=
    MetaMathlibExt.division_free_cyclic_binomial_recurrences 4 3 (by decide) (by decide) 2
  dsimp only
  intro E
  have E' := (H 6).mp (by simpa only [map_ofNat] using E)
  have P := E' 2 (by decide)
  have F0 : f 0 = 0 := I 0 (by decide)
  have F1 : f 1 = 0 := I 1 (by decide)
  have F2 : f 2 = 1 := I 2 (by decide)
  have step (j : ℕ) : f (j + 3) = f j + 2 * f (j + 2) := by
    have Q := R j
    norm_num [Finset.sum_range_succ, Nat.choose] at Q
    have h1 : (8 : ZMod 4) = 0 := by decide
    have h2 : (12 : ZMod 4) = 0 := by decide
    have h3 : (6 : ZMod 4) = 2 := by decide
    linear_combination Q + f j * h1 - f (j + 1) * h2 + f (j + 2) * h3
  have F3 := step 0
  have F4 := step 1
  have F5 := step 2
  have F6 := step 3
  have F7 := step 4
  have F8 := step 5
  norm_num at F3 F4 F5 F6 F7 F8 P
  rw [F0, F2] at F3
  rw [F1, F3] at F4
  rw [F2, F4] at F5
  rw [F3, F5] at F6
  rw [F4, F6] at F7
  rw [F5, F7] at F8
  rw [F8, F2] at P
  revert P
  decide
