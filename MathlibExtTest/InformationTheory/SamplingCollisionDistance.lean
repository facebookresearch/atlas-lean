/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SamplingCollisionDistance

open InformationTheory Real

-- On three labels the second draw repeats the first with probability one third.
example : let P := fun x : Fin 2 → Fin 3 => if Function.Injective x then (1 : ℝ) / 6 else 0
    (∑ x, |P x - 1 / 9|) / 2 = 1 / 3 := by
  have h := (sampling_collision_distance 3 2 (by decide) (by decide)).1
  norm_num [Nat.descFactorial] at h ⊢
  exact h
