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

-- A nondegenerate cross ratio where both channel values are rational.
example : blockPlus (576 / 625) = 4 / 5 := by norm_num [blockPlus, spinBlock]

example : blockMinus (576 / 625) = 3 / 5 := by norm_num [blockMinus, spinBlock]

-- The ordered Wronskian distinguishes the two channels and fixes its normalization.
example : blockWronskian (576 / 625) = 625 / 672 := by
  rw [blockWronskian_eq (by norm_num)]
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
