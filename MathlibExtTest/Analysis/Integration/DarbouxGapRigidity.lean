/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DarbouxGapRigidity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Integration Set

private def twoCells : Partition 0 2 where
  n := 2
  points := ![0, 1, 2]
  ordered := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> norm_num
  first := rfl
  last := rfl

-- For f(x)=x and two unit cells the endpoint increment attains the bound.
example : (1 : ℝ) * |id (2 : ℝ) - id 0| =
    upperDarbouxSum id twoCells - lowerDarbouxSum id twoCells := by
  unfold upperDarbouxSum lowerDarbouxSum
  dsimp only [twoCells]
  erw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [csSup_Icc, csInf_Icc]

-- A spike at the common endpoint is enough to prevent equality for *every* partition.
example (P : Partition 0 2) :
    lowerDarbouxSum (fun x : ℝ => if x = 1 then 1 else 0) P ≠
      upperDarbouxSum (fun x : ℝ => if x = 1 then 1 else 0) P := by
  let f (x : ℝ) : ℝ := if x = 1 then 1 else 0
  have hlo : BddBelow (f '' Icc 0 2) := ⟨0, by rintro _ ⟨x, _, rfl⟩; dsimp [f]; split <;> norm_num⟩
  have hhi : BddAbove (f '' Icc 0 2) := ⟨1, by rintro _ ⟨x, _, rfl⟩; dsimp [f]; split <;> norm_num⟩
  intro heq
  have h := (lowerDarbouxSum_eq_upperDarbouxSum_iff_constant P hlo hhi).mp heq 1
    (by norm_num [mem_Icc])
  norm_num [f] at h

-- Conversely, values outside the interval have no effect on this criterion.
example (P : Partition 0 2) (f : ℝ → ℝ) (h : ∀ x ∈ Icc (0 : ℝ) 2, f x = 7) :
    lowerDarbouxSum f P = upperDarbouxSum f P := by
  have hlo : BddBelow (f '' Icc 0 2) := ⟨7, by rintro _ ⟨x, hx, rfl⟩; exact (h x hx).ge⟩
  have hhi : BddAbove (f '' Icc 0 2) := ⟨7, by rintro _ ⟨x, hx, rfl⟩; exact (h x hx).le⟩
  exact (lowerDarbouxSum_eq_upperDarbouxSum_iff_constant P hlo hhi).mpr fun x hx =>
    (h x hx).trans (h 0 (by norm_num [mem_Icc])).symm

-- Recover the upper bound for interior points in reverse order, not just the partition endpoints.
example {f : ℝ → ℝ} (hl : BddBelow (f '' Icc 0 2)) (hu : BddAbove (f '' Icc 0 2)) :
    |f (3 / 2) - f (1 / 2)| ≤ upperDarbouxSum f twoCells - lowerDarbouxSum f twoCells := by
  have hw (i : Fin twoCells.n) : (1 : ℝ) ≤ twoCells.points i.succ - twoCells.points i.castSucc := by
    fin_cases i
    · change (1 : ℝ) ≤ 1 - 0; norm_num
    · change (1 : ℝ) ≤ 2 - 1; norm_num
  simpa only [one_mul] using width_mul_abs_sub_le_darboux_gap twoCells hl hu zero_le_one hw
    (x := 3 / 2) (y := 1 / 2) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
