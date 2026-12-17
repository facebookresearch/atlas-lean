/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.TautCorridor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExtTest.Analysis.Variational

open MathlibExt.Analysis.Variational Finset

-- Widths 1, 2, 1 and then unit steps. The path turns at the floor at vertex 1,
-- then at the ceiling at vertex 2. The terminal singleton pins the height at 5.
private def w (i : ℕ) : ℝ := if i = 1 then 2 else 1
private def L : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => -2
  | _ + 3 => 5
private def U : ℕ → ℝ
  | 0 => 0
  | 1 => 6
  | 2 => 1
  | _ + 3 => 5
private def x : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | _ + 3 => 5

private theorem width (i : ℕ) : 0 < w i := by unfold w; split <;> norm_num

private theorem taut : TautCorridor w L U x := by
  constructor
  · rintro (_ | _ | _ | i) <;> norm_num [x, L, U]
  · rintro (_ | _ | _ | i) <;> norm_num [corridorSlope, x, w, L, U]

-- The same three slopes work for any convex cost, including nonsmooth ones.
example {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (y : ℕ → ℝ)
    (h : ∀ j ≤ 3, L j ≤ y j ∧ y j ≤ U j) :
    φ 3 + 2 * φ (-1) + φ 4 ≤ φ (y 1) + 2 * φ ((y 2 - y 1) / 2) + φ (5 - y 2) := by
  have e₀ : y 0 = 0 := le_antisymm (h 0 (by decide)).2 (h 0 (by decide)).1
  have e₃ : y 3 = 5 := le_antisymm (h 3 le_rfl).2 (h 3 le_rfl).1
  have cmp := tautCorridor_minimizes width taut 0 3 (y := y)
    (by simpa using h) e₀ e₃ hφ
  norm_num [sum_range_succ, corridorSlope, w, x, e₀, e₃] at cmp
  exact cmp

-- On the last two segments, varying the height at vertex 2 costs at least
-- three halves of the squared displacement from the ceiling.
example (b : ℝ) (hb : -2 ≤ b ∧ b ≤ 1) :
    3 / 2 * (b - 1) ^ 2 ≤ 2 * ((b - 3) / 2) ^ 2 + (5 - b) ^ 2 - 18 := by
  let y := Function.update x 2 b
  have hy : ∀ j ≤ 2, L (1 + j) ≤ y (1 + j) ∧ y (1 + j) ≤ U (1 + j) := by
    rintro (_ | _ | _ | j) hj
    · norm_num [y, Function.update, x, L, U]
    · simpa [y, Function.update, L, U] using hb
    · norm_num [y, Function.update, x, L, U]
    · omega
  have cmp := tautCorridor_energy_gap width taut 1 2 hy (by rfl) (by rfl)
  norm_num [sum_range_succ, corridorSlope, w, y, Function.update, x] at cmp
  linarith only [cmp]

-- The bands have no common upper bound. The initial height is arbitrary within its band.
example (c : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) : ∃ z, z 0 = c ∧
    TautCorridor w (fun i => (i : ℝ) ^ 2 - 1) (fun i => (i : ℝ) ^ 2 + 1) z := by
  apply exists_tautCorridor width (fun i => by linarith)
  simpa using hc

end MathlibExtTest.Analysis.Variational
