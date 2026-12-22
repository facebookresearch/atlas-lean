/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PairProductionPayroll
import Mathlib.Tactic

open MathlibExt.GameTheory.PairProductionPayroll

example : stable (fun _ : Fin 2 => (1 : ℝ) / 2) := by
  intro S; rw [Finset.sum_const, nsmul_eq_mul]
  have h : ((S.card / 2 : ℕ) : ℝ) * 2 ≤ (S.card : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self S.card 2
  linarith only [h]
