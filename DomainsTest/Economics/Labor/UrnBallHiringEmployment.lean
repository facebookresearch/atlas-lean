/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.UrnBallHiringEmployment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for the urn-ball hiring and employment probabilities

The applicant's hiring probability at an empty queue, the firm's hiring probability as the queue
length times the applicant's, and the maximal queue length `1` when `C / S = e - 2`, which holds
because `e^a - 1 - a` is strictly increasing on `[0, ∞)`.
-/

@[expose] public noncomputable section

open WantedExt.Economics.UrnBallHiringEmploymentWanted

namespace DomainsTest.Economics.Labor.UrnBallHiringEmployment

example : (urnBallHiringEmployment 1 1 one_pos one_pos).1.applicantHireProb 0 = 1 :=
  (urnBallHiringEmployment 1 1 one_pos one_pos).2.2.2.1

-- The firm's hiring probability is the queue length times the applicant's hiring probability.
example (C S : ℝ) (hC : 0 < C) (hS : 0 < S) (a : ℝ) (ha : 0 < a) :
    (urnBallHiringEmployment C S hC hS).1.hireProb a =
      a * (urnBallHiringEmployment C S hC hS).1.applicantHireProb a := by
  obtain ⟨h1, h2, -⟩ := (urnBallHiringEmployment C S hC hS).2
  rw [h1 a ha.le, h2 a ha]
  field_simp

-- `e^a - 1 - a` is strictly increasing on `[0, ∞)`, so the maximal queue length is the only
-- positive root; for `C / S = e - 2` it is `1`.
example : (urnBallHiringEmployment (Real.exp 1 - 2) 1
    (by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]) one_pos).1.maxQueueLength = 1 := by
  set d := urnBallHiringEmployment (Real.exp 1 - 2) 1
    (by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]) one_pos
  obtain ⟨hpos, hroot⟩ := d.2.2.2.2.2
  have mono : StrictMonoOn (fun a : ℝ => Real.exp a - 1 - a) (Set.Ici 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h2 : (y - x) + 1 < Real.exp (y - x) := Real.add_one_lt_exp (by linarith)
    have h3 : Real.exp y = Real.exp x * Real.exp (y - x) := by
      rw [← Real.exp_add]; ring_nf
    simp only
    nlinarith
  have h : (fun a : ℝ => Real.exp a - 1 - a) d.1.maxQueueLength =
      (fun a : ℝ => Real.exp a - 1 - a) 1 := by
    simp only [hroot]; ring
  exact mono.injOn (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr zero_le_one) h

end DomainsTest.Economics.Labor.UrnBallHiringEmployment
