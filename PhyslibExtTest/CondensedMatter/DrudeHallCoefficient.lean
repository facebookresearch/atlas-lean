/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.DrudeHallCoefficient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Drude Hall coefficient

## 1. Opposite carrier charges and the zero-field limit
-/

open Matrix
open WantedExt.Physics (drude_hall_coefficient)

-- The fields in the regressions below satisfy the steady-state hypothesis, including at b = 0.
example (b : ℝ) :
    (-2 : ℝ) • (![1, -b, 0] + ![-1, 0, 0] ⨯₃ ![0, 0, b]) - ((4 : ℝ) / 2) • ![-1, 0, 0] = 0 ∧
    (2 : ℝ) • (![1, b, 0] + ![1, 0, 0] ⨯₃ ![0, 0, b]) - ((4 : ℝ) / 2) • ![1, 0, 0] = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [cross_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

-- Negative charge and negative drift give a positive current, but a negative Hall coefficient.
example {E : Fin 3 → ℝ}
    (h : (-2 : ℝ) • (E + ![-1, 0, 0] ⨯₃ ![0, 0, 5]) - ((4 : ℝ) / 2) • ![-1, 0, 0] = 0) :
    E 0 = 1 ∧ E 1 = -5 ∧ E 2 = 0 ∧ E 1 / 30 = -(1 / 6) ∧
      (¬ 0 < E 1 / 30) ∧ (3 : ℝ) = 1 / (2 * |E 1 / 30|) := by
  have hj : ((3 : ℝ) * -2) • ![-1, 0, 0] = (![6, 0, 0] : Fin 3 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul]
  obtain ⟨hx, hz, hy, hHall⟩ :=
    (drude_hall_coefficient (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).2
      6 (by norm_num) hj
  obtain ⟨hr, hs, hn⟩ := hHall (by norm_num)
  norm_num at hx hy hr
  rw [show (6 : ℝ) * 5 = 30 by norm_num] at hs hn
  rw [show |(-2 : ℝ)| = 2 by norm_num] at hn
  have hnot : ¬ 0 < E 1 / 30 := fun hpos ↦ (show ¬ 0 < (-2 : ℝ) by norm_num) (hs.mp hpos)
  exact ⟨hx, hy, hz, hr, hnot, hn⟩

-- Reversing the charge and the drift preserves the current and reverses the Hall field.
example {E : Fin 3 → ℝ}
    (h : (2 : ℝ) • (E + ![1, 0, 0] ⨯₃ ![0, 0, 5]) - ((4 : ℝ) / 2) • ![1, 0, 0] = 0) :
    E 0 = 1 ∧ E 1 = 5 ∧ E 2 = 0 ∧ E 1 / 30 = 1 / 6 ∧
      0 < E 1 / 30 ∧ (3 : ℝ) = 1 / (2 * |E 1 / 30|) := by
  have hj : ((3 : ℝ) * 2) • ![1, 0, 0] = (![6, 0, 0] : Fin 3 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul]
  obtain ⟨hx, hz, hy, hHall⟩ :=
    (drude_hall_coefficient (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).2
      6 (by norm_num) hj
  obtain ⟨hr, hs, hn⟩ := hHall (by norm_num)
  norm_num at hx hy hr
  rw [show (6 : ℝ) * 5 = 30 by norm_num] at hs hn
  rw [show |(2 : ℝ)| = 2 by norm_num] at hn
  exact ⟨hx, hy, hz, hr, hs.mpr (by norm_num), hn⟩

-- No division by the magnetic field is needed to recover the longitudinal response.
example {E : Fin 3 → ℝ}
    (h : (2 : ℝ) • (E + ![1, 0, 0] ⨯₃ ![0, 0, 0]) - ((4 : ℝ) / 2) • ![1, 0, 0] = 0) :
    E 0 = 1 ∧ E 1 = 0 ∧ E 2 = 0 := by
  have hj : ((3 : ℝ) * 2) • ![1, 0, 0] = (![6, 0, 0] : Fin 3 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul]
  obtain ⟨hx, hz, hy, _⟩ :=
    (drude_hall_coefficient (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).2
      6 (by norm_num) hj
  norm_num at hx hy
  exact ⟨hx, hy, hz⟩
