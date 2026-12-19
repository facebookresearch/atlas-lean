/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UniformScalarCellDistortion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open InformationTheory
open scoped BigOperators

private def cut : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 3

private noncomputable def center (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 2

-- The midpoints are correct, but the two widths are 1 and 2. Distortion is
-- 1/4 rather than the optimal 3/16: the excess 1/16 is entirely a width penalty.
example :
    (∑ i ∈ Finset.range 2, (∫ x in cut i..cut (i + 1), (x - center i) ^ 2)) / 3 =
      1 / 4 := by
  have ht (i : ℕ) (hi : i < 2) : cut i ≤ cut (i + 1) := by
    interval_cases i <;> norm_num [cut]
  have H := uniform_scalar_cell_distortion (N := 2) cut center (by decide) ht
    (by norm_num [cut])
  have hx := H.1
  norm_num [Finset.sum_range_succ, cut, center] at hx ⊢; assumption

-- Conversely, on equal unit cells the optimal distortion forces both
-- reconstruction values; the theorem does not merely exhibit good centers.
example (z : ℕ → ℝ)
    (he : (∑ i ∈ Finset.range 2,
        (∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), (x - z i) ^ 2)) / 2 = 1 / 12) :
    z 0 = 1 / 2 ∧ z 1 = 3 / 2 := by
  let t : ℕ → ℝ := fun i => (i : ℝ)
  have ht (i : ℕ) (_hi : i < 2) : t i ≤ t (i + 1) := by
    dsimp [t]
    exact_mod_cast Nat.le_succ i
  have H := uniform_scalar_cell_distortion (N := 2) t z (by decide) ht (by norm_num [t])
  have opt := H.2.2.mp (by simpa [t] using he)
  constructor
  · have h := (opt 0 (by decide)).2
    norm_num [t] at h ⊢; assumption
  · have h := (opt 1 (by decide)).2
    norm_num [t] at h ⊢; assumption
