/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KBoxLongAscentMoments

/-! # Boundary and moment checks for long ascents of box paths -/

open MetaMathlibExt SkewDyckStep

-- Here the cleared second identity is 0 = 0; the raw square sum is actually 1.
example : (∑ w ∈ kBoxPaths 1 1, skewLongAscents w) = 1 ∧
    (∑ w ∈ kBoxPaths 1 1, skewLongAscents w ^ 2) = 1 := by
  rw [kBoxPaths_one_one]
  decide

-- Two size-two box words have different numbers of marked ascents.
example : skewLongAscents (boxWord 1 [3, 2]) = 2 ∧ skewLongAscents (boxWord 1 [4, 1]) = 1 := by
  decide

-- At size two, the raw square moment differs both from the first moment and its square.
example : (∑ w ∈ kBoxPaths 1 2, skewLongAscents w) = 3 ∧
    (∑ w ∈ kBoxPaths 1 2, skewLongAscents w ^ 2) = 5 := by
  obtain ⟨h₁, h₂⟩ := sum_kBoxPaths_longAscents (k := 1) (n := 2) (by decide) (by decide)
  rw [show (1 + 2) * 2 - 3 = 3 by decide,
    show (1 + 1) * 2 ^ 2 - 2 - 1 = 5 by decide,
    show (3 : ℕ).choose (2 - 1) = 3 by decide] at h₂
  exact ⟨h₁, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (h₂.trans (Nat.mul_comm 5 3))⟩
