/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CuttingFrequencyDetermination
import Mathlib.Tactic.NormNum

/-!
# Tests for the cutting frequency determination score
-/

open Domains.Biology.ComputationalBiology.CuttingFrequencyDetermination

/-! The source's worked examples, with positions numbered as in the source and the mismatch types
`0` for rG:dA and `1` for rC:dT. The activity table `act` records the measured relative
activities `0.67` of rG:dA at position 6, `0.57` of rG:dA at position 7 and `0.87` of rC:dT at
position 10, and `1` for every other pair, and the site `site` mismatches by rC:dT at position 10
and by rG:dA elsewhere. -/

set_option quotPrecheck false in
local notation "act" => (fun (p : ℕ) (q : ℕ) ↦ if (p, q) = (6, 0) then (67 : ℝ) / 100
  else if (p, q) = (7, 0) then 57 / 100 else if (p, q) = (10, 1) then 87 / 100 else 1)

set_option quotPrecheck false in
local notation "site" => (fun p : ℕ ↦ if p = 10 then 1 else 0)

/-- A perfectly matched site with a canonical motif scores `1`: the empty product. -/
example : cfdScore 1 act site ∅ = 1 := by
  simp [cfdScore]

/-- A single rG:dA mismatch at position 6 gives the score `0.67` of that mismatch alone. -/
example : cfdScore 1 act site {6} = 67 / 100 := by
  norm_num [cfdScore]

/-- An rG:dA mismatch at position 7 and an rC:dT mismatch at position 10 multiply their
activities, `0.57 * 0.87 = 0.4959`, which the source reports to two digits as `0.50`. -/
example : cfdScore 1 act site {7, 10} = 4959 / 10000 := by
  norm_num [cfdScore, Finset.prod_pair]

/-- A motif of relative activity `0.26` multiplies the score of the same two mismatches by that
factor. -/
example : cfdScore (26 / 100) act site {7, 10} = 26 / 100 * (4959 / 10000) := by
  norm_num [cfdScore, Finset.prod_pair]

/-- Non-vacuity of the hypotheses and of the first four clauses on the two-mismatch guide: its
score lies in `[0, 1]`, a site with no mismatch scores the motif activity `1`, and mismatching
position 6 as well multiplies the score by `0.67`, which lowers it to `0.332253`. -/
example : cfdScore 1 act site {7, 10} ∈ Set.Icc (0 : ℝ) 1 ∧ cfdScore 1 act site ∅ = 1 ∧
    cfdScore 1 act site {6, 7, 10} = 67 / 100 * (4959 / 10000) ∧
    cfdScore 1 act site {6, 7, 10} ≤ cfdScore 1 act site {7, 10} := by
  obtain ⟨hempty, hIcc, hinsert, hmono⟩ :=
    cfdScore_spec (ι := ℕ) (τ := ℕ) 1 act site {7, 10} (by norm_num)
      (fun p ↦ by simp only [Set.mem_Icc]; split_ifs <;> norm_num)
  refine ⟨hIcc, hempty, ?_, hmono {6, 7, 10} (by decide)⟩
  rw [show ({6, 7, 10} : Finset ℕ) = insert 6 {7, 10} from rfl, hinsert 6 (by decide)]
  norm_num [cfdScore, Finset.prod_pair]

/-- The hypothesis that every mismatch activity lies in `[0, 1]` is needed: an activity of `2`
would give the score `2`, outside the range of the score. -/
example : cfdScore 1 (fun (_ : ℕ) (_ : ℕ) ↦ (2 : ℝ)) site {7} = 2 ∧
    (2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 := by
  norm_num [cfdScore]
