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

-- With no draws both distributions are the point mass on the empty draw.
example : let P := fun x : Fin 0 → Fin 3 => if Function.Injective x then (1 : ℝ) / 1 else 0
    (∑ x, |P x - 1 / 1|) / 2 = 0 ∧ (∑ x, P x * log (P x / (1 / 1))) = 0 := by
  have h := sampling_collision_distance 3 0 (by decide) (by decide)
  norm_num [Nat.descFactorial] at h ⊢
  exact h

-- Two draws from two labels collide with probability one half.
example : let P := fun x : Fin 2 → Fin 2 => if Function.Injective x then (1 : ℝ) / 2 else 0
    (∑ x, |P x - 1 / 4|) / 2 = 1 / 2 ∧ (∑ x, P x * log (P x / (1 / 4))) = log 2 := by
  have h := sampling_collision_distance 2 2 (by decide) (by decide)
  norm_num [Nat.descFactorial] at h ⊢
  rw [show -log (1 / 2 : ℝ) = log 2 by rw [one_div, Real.log_inv, neg_neg]] at h
  exact h
