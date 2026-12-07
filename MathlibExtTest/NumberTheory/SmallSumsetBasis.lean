/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallSumsetBasis
import Mathlib.Tactic.NormNum

open Pointwise
open MathlibExt.NumberTheory.SmallSumsetBasisErdosProblem806Wanted

-- Use one positive threshold for all sufficiently large n and instantiate with
-- two endpoints that move apart with n. The basis still has the small-size bound.
example : ∀ᶠ n : ℕ in Filter.atTop, ∃ B : Finset ℤ,
    ({1, (n : ℤ)} : Finset ℤ) ⊆ B + B ∧ (B.card : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt n := by
  filter_upwards [smallBasisCoversSqrtSets_holds (1 / 4) (by norm_num),
    Filter.eventually_ge_atTop (4 : ℕ)] with n h hn
  apply h
  · have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show 1 ≤ n by omega)
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
  · have hc : ({1, (n : ℤ)} : Finset ℤ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    calc
      _ ≤ (2 : ℝ) := by exact_mod_cast hc
      _ = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by norm_num; exact hn)
