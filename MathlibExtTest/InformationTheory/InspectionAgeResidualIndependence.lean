/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InspectionAgeResidualIndependence
import Mathlib.Tactic

open InformationTheory

-- A deterministic gap of length two makes the two inspected counts dependent:
-- only (0,1) and (1,0) can occur, never (0,0) or (1,1).
example : let p := fun n : ℕ => if n=1 then (1:ℝ) else 0
    ¬∃ a b : ℕ → ℝ,∀ i j,p (i+j)/2=a i*b j := by
  intro p rank
  have mass : HasSum p 1 := by
    simpa only [p] using (hasSum_ite_eq (1:ℕ) (1:ℝ))
  have cert := inspection_age_residual_independence p (fun n => by simp [p]; split <;> norm_num)
    mass 2 (by norm_num)
  have impossible := (cert.2.mp (cert.1.mp rank)).1
  norm_num [p] at impossible
