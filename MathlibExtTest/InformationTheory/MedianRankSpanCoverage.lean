/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MedianRankSpanCoverage
import Mathlib.Tactic

open Finset InformationTheory

-- With nine fair signs and windows of three ranks, starts three and four tie.
-- Each covers 336 of 512 sign patterns. The earlier start two is suboptimal.
example : let W := fun i : ℕ => ∑ j ∈ range 3,Nat.choose 9 (i+j)
    W 3=336 ∧ (∀ j,j+3≤10 → W j≤W 3) ∧ (∀ j,j+3≤10 → W j≤W 4) ∧ W 2<W 3 := by
  intro W
  have h := median_rank_span_coverage 9 3 (by decide) (by decide)
  exact ⟨by decide,(h.2.2 3 (by decide)).mpr (by decide),
    (h.2.2 4 (by decide)).mpr (by decide),((h.2.1 2 (by decide)).2).mpr (by decide)⟩
