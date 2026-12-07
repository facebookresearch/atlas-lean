/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Ramanujan.CentralBinomialPiSeries

namespace MathlibExtTest.Analysis.Ramanujan

open MathlibExt.Analysis.Ramanujan

example : HasSum (fun n : ℕ => (6 * n + 1 : ℝ) * (n.centralBinom : ℝ) ^ 3 / 256 ^ n)
    (4 / Real.pi) := hasSum_centralBinom_cube_div_256

example : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (6 * n + 1) * (n.centralBinom : ℝ) ^ 3 / 512 ^ n)
    (2 * Real.sqrt 2 / Real.pi) := hasSum_centralBinom_cube_div_neg512

example : (6 * 1 + 1 : ℝ) * ((1 : ℕ).centralBinom : ℝ) ^ 3 / 256 = 7 / 32 := by
  norm_num [Nat.centralBinom, Nat.choose]

example : (-1 : ℝ) * (6 * 1 + 1) * ((1 : ℕ).centralBinom : ℝ) ^ 3 / 512 = -(7 / 64) := by
  norm_num [Nat.centralBinom, Nat.choose]

example : ¬ HasSum (fun n : ℕ => (6 * n + 1 : ℝ) * (n.centralBinom : ℝ) ^ 3 / 256 ^ n)
    (5 / Real.pi) := by
  intro h
  have := h.unique hasSum_centralBinom_cube_div_256
  have := Real.pi_pos
  field_simp at *
  norm_num at *

end MathlibExtTest.Analysis.Ramanujan
