/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DarbouxDetectsRefinement
import Mathlib.Tactic.NormNum

open Set MathlibExt.Analysis.Integration

-- Lebl's question asks about both directions of monotonicity. A single bounded continuous
-- function has a strict peak at the two-cell grid: its one- and three-cell lower sums are smaller.
example : ∃ f : ℝ → ℝ, BddBelow (f '' Icc 0 1) ∧ BddAbove (f '' Icc 0 1) ∧
    Monotone f ∧ LipschitzWith 1 f ∧
    lowerDarbouxSum f (Partition.uniform zero_lt_one 1 (by decide)) <
      lowerDarbouxSum f (Partition.uniform zero_lt_one 2 (by decide)) ∧
    lowerDarbouxSum f (Partition.uniform zero_lt_one 3 (by decide)) <
      lowerDarbouxSum f (Partition.uniform zero_lt_one 2 (by decide)) := by
  have h := (lowerDarbouxSum_uniform_le_iff_dvd (a := 0) (b := 1) zero_lt_one
    (by decide : 0 < 2) (by decide : 0 < 3)).not.mpr (by decide)
  push Not at h
  obtain ⟨f, hf, hl, h₃₂⟩ := h
  have h₁₃ := (lowerDarbouxSum_uniform_le_iff_dvd (a := 0) (b := 1) zero_lt_one
    (by decide : 0 < 1) (by decide : 0 < 3)).mpr (one_dvd _) f hf hl
  exact ⟨f, isCompact_Icc.bddBelow_image hl.continuous.continuousOn,
    isCompact_Icc.bddAbove_image hl.continuous.continuousOn, hf, hl, h₁₃.trans_lt h₃₂, h₃₂⟩

-- Equal step counts are not required: from six cells to eighteen every test increases weakly.
example {f : ℝ → ℝ} (h : Monotone f) (hL : LipschitzWith 1 f) :
    lowerDarbouxSum f (Partition.uniform (by norm_num : (-3 : ℝ) < 7) 6 (by decide)) ≤
      lowerDarbouxSum f (Partition.uniform (by norm_num : (-3 : ℝ) < 7) 18 (by decide)) :=
  (lowerDarbouxSum_uniform_le_iff_dvd (by norm_num) (by decide) (by decide)).mpr
    (by decide) f h hL

-- The universal comparison recovers every individual breakpoint, for arbitrary partitions.
example {a b : ℝ} (P Q : Partition a b) (x : ℝ) (hx : x ∈ P.pointSet)
    (h : ∀ f : ℝ → ℝ, Monotone f → LipschitzWith 1 f →
      lowerDarbouxSum f P ≤ lowerDarbouxSum f Q) : x ∈ Q.pointSet :=
  (Partition.isRefinement_iff_lowerDarbouxSum_mono.mpr h) hx
