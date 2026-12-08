/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SchaeferGordon
import Mathlib.Tactic.NormNum

/-! # Checks for Schaefer's MSY and Gordon's bionomic equilibrium -/

open Domains.Biology.Ecology.SchaeferGordon

-- Schaefer MSY with `k₁ = 2`, `L = 10`: max catch is `2 * 10^2 / 4 = 50`, attained uniquely at `5`.
example (P : ℝ) : naturalIncrease 2 10 P ≤ 50 := by
  have h := (naturalIncrease_le 2 10 (by norm_num) (by norm_num) P).1
  norm_num at h
  exact h

example : naturalIncrease 2 10 5 = 50 := by
  have h := (naturalIncrease_le 2 10 (by norm_num) (by norm_num) 5).2
  norm_num at h
  exact h

example : naturalIncrease 2 10 0 < 50 := by
  have h := naturalIncrease_le 2 10 (by norm_num) (by norm_num) 0
  have hne : naturalIncrease 2 10 0 ≠ 2 * 10 ^ 2 / 4 := by
    intro heq
    have h0 : (0 : ℝ) = 10 / 2 := h.2.mp heq
    norm_num at h0
  have hlt := lt_of_le_of_ne h.1 hne
  norm_num at hlt
  exact hlt

-- Gordon bionomic equilibrium exists when `c / (π * q) = 4 / (2 * 1) = 2 < 10 = K`.
example : ∃ P E, IsBionomicEquilibrium 3 10 1 2 4 P E := by
  have h := (bionomicEquilibrium_iff 3 10 1 2 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  exact h.mpr (by norm_num)

example {P E : ℝ} (heq : IsBionomicEquilibrium 3 10 1 2 4 P E) :
    P = 2 ∧ E = 12 / 5 := by
  have h := (bionomicEquilibrium_iff 3 10 1 2 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 P E heq
  norm_num at h
  exact h

-- No bionomic equilibrium at the threshold `c / (π * q) = 20 / (2 * 1) = 10 = K`.
example : ¬ ∃ P E, IsBionomicEquilibrium 3 10 1 2 20 P E := by
  have h := (bionomicEquilibrium_iff 3 10 1 2 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  intro hex
  have hlt := h.mp hex
  norm_num at hlt
