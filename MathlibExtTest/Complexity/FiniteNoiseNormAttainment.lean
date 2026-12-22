/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteNoiseNormAttainment
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

-- Two equally weighted points, `r = 1/2` and `p = 1`: the optimizer lies on the unit level,
-- every point of the level sits in the coordinate box, and the sharp inequality holds, also at
-- the zero input, where the constraint vanishes.
example :
    let w := fun _ : Bool => (1 : ℝ) / 2
    let G := fun f : Bool → ℝ =>
      (1 / 2 : ℝ) ^ 2 * (∑ i, w i * f i ^ 2) + (1 - (1 / 2 : ℝ) ^ 2) * (∑ i, w i * f i) ^ 2
    let F := fun f : Bool → ℝ => ∑ i, w i * |f i| ^ (1 : ℝ)
    (∀ f, G f = 1 → ∀ i, |f i| ≤ 1 / (1 / 2 * Real.sqrt (w i))) ∧
      ∃ h, G h = 1 ∧ (∀ f, F h * G f ^ ((1 : ℝ) / 2) ≤ F f) ∧ G 0 = 0 ∧
        F h * G 0 ^ ((1 : ℝ) / 2) ≤ F 0 := by
  intro w G F
  obtain ⟨-, box, h, hs, -, hin⟩ := finite_noise_norm_attainment w (fun _ => by norm_num [w])
    (by norm_num [w]) (p := 1) (r := 1 / 2) one_pos ⟨by norm_num, by norm_num⟩
  exact ⟨box, h, hs, hin, by simp [G], hin 0⟩
