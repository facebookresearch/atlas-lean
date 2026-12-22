/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseDensityInball
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (hn : 0 < n) (b : ℝ) (hb : 0 ≤ b)
    (small : b*((2:ℝ)^n-1) ≤ 1) (h : BoolCube n → ℝ)
    (center : (𝔼 x, h x) = 0) (energy : (𝔼 x, h x^2) ≤ b) : ∀ x, 0 ≤ 1+h x := by
  have e := (cube_noise_density_inball hn 1 (by norm_num) b hb).mpr (by simpa [show (1:ℝ)+1=2 by norm_num] using small)
  obtain ⟨p,pos,_,eq⟩ := e h center energy
  rw [boolNoiseOp_one] at eq; intro x; exact (congrFun eq x) ▸ pos x
