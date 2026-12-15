/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.IsingSpinBlocks
import Mathlib.Tactic.NormNum

/-! Diagnostics for the reduced Ising four-spin blocks. -/

open ConformalFieldTheory.Ising

private lemma sqrt_one_sub_example : Real.sqrt (1 - (576 / 625 : ℝ)) = 7 / 25 := by
  convert Real.sqrt_sq (show (0 : ℝ) ≤ 7 / 25 by norm_num) using 1
  congr 1
  norm_num

-- A nondegenerate cross ratio where both channel values are rational.
example : blockPlus (576 / 625) = 4 / 5 := by
  rw [blockPlus, spinBlock, sqrt_one_sub_example]
  rw [show (1 + (1 : ℝ) * (7 / 25)) / 2 = (4 / 5 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example : blockMinus (576 / 625) = 3 / 5 := by
  rw [blockMinus, spinBlock, sqrt_one_sub_example]
  rw [show (1 + (-1 : ℝ) * (7 / 25)) / 2 = (3 / 5 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

-- The ordered Wronskian distinguishes the two channels and fixes its normalization.
example : blockWronskian (576 / 625) = 625 / 672 := by
  rw [blockWronskian_eq (by norm_num), sqrt_one_sub_example]
  have h : Real.sqrt (576 / 625 : ℝ) = 24 / 25 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 24 / 25 by norm_num) using 1
    congr 1
    norm_num
  rw [h]
  norm_num

-- Both open-interval branches solve the actual derivative-based BPZ equation.
example : bpzOperator blockPlus (1 / 2) = 0 :=
  spinBlock_bpz (Or.inl rfl) (by norm_num)

example : bpzOperator blockMinus (1 / 2) = 0 :=
  spinBlock_bpz (Or.inr rfl) (by norm_num)

#print axioms ConformalFieldTheory.Ising.differentiableAt_deriv_spinBlock
#print axioms ConformalFieldTheory.Ising.spinBlock_bpz
#print axioms ConformalFieldTheory.Ising.blockPlus_crossing
#print axioms ConformalFieldTheory.Ising.blockMinus_crossing
#print axioms ConformalFieldTheory.Ising.blockWronskian_eq
