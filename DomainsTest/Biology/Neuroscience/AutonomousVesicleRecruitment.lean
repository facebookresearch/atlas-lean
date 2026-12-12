/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.AutonomousVesicleRecruitment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Boundary and indexing checks for autonomous release sites -/

open SynapticReleaseSite
open scoped NNReal

-- No vacancies (or no occupied sites): the mean of the missing population is zero.
example {n : ℕ} (r : Fin n → ℝ≥0) : meanRate (fun _ => 0) r = 0 := by
  simp [meanRate]

-- Only the middle of three sites is empty. Recruitment sees that site alone;
-- release averages the distinct rates 2 and 4 at the two occupied sites.
example :
    meanRate (n := 3) (fun i => if i = 1 then 1 else 0) (fun i => if i = 1 then 5 else 90) = 5 ∧
    meanRate (n := 3) (fun i => if i = 1 then 0 else 1) (fun i => if i = 0 then 2 else 4) = 3 := by
  norm_num [meanRate, Fin.sum_univ_succ]

-- A pool with four occupied sites recruits and releases 16 units per second, but
-- the capacity estimate must add those four to the eight inferred from the flux.
example : (12 : ℝ) = 1 * 16 / 2 + 4 := by
  exact steadyStateCapacity (N := 12) (x := 4) (α := 2) (β := 4) (R := 1) (ν := 16)
    (by norm_num) (by norm_num) (by norm_num)

-- Starting full and ending empty, release in excess of capacity is exactly recruitment.
example {N : ℕ} {x α β : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hstart : x 0 = N) (hend : x t = 0)
    (hc : ContinuousOn x (Set.Icc 0 t))
    (hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt x (α s * (N - x s) - β s * x s) s)
    (ha : IntervalIntegrable (fun s => α s * (N - x s)) MeasureTheory.volume 0 t)
    (hb : IntervalIntegrable (fun s => β s * x s) MeasureTheory.volume 0 t) :
    (∫ s in 0..t, β s * x s) - N = ∫ s in 0..t, α s * (N - x s) := by
  have h := cumulativeRelease ht hc hd ha hb
  rw [hstart, hend, sub_zero] at h
  linarith

-- A unit-capacity pool starting empty recovers to 1 − exp(−αt), not exp(−αt).
example {x : ℝ → ℝ} {α : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (hx : x 0 = 0)
    (hc : ContinuousOn x (Set.Icc 0 t))
    (hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt x ((α : ℝ) * (1 - x s)) s) :
    x t = 1 - Real.exp (-((α : ℝ) * t)) := by
  have h := restRecovery (N := 1) (α := α) ht hc (by simpa using hd)
  simp only [Nat.cast_one, hx, sub_zero, one_mul] at h
  linarith

-- Release in bin zero creates four vacancies in bin one. Two are recruited there;
-- the next update uses the remaining two plus one new release, at a different rate.
example : segmentState (fun k => if k = 0 then 4 else 1)
    (fun k => if k = 0 then 1 / 2 else 1 / 4) 1 2 = (3, 3 / 4) := by
  norm_num [segmentState]
