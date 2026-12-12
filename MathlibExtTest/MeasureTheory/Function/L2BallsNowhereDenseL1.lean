/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Function.L2BallsNowhereDenseL1
import Mathlib.Topology.GDelta.Basic

open MeasureTheory Set

-- Each `Aₙ` is nowhere dense in `L¹([0,1])`.
example (n : ℕ) : IsNowhereDense
    {f : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) |
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ n} := by
  obtain ⟨hc, hi⟩ := L2BallsNowhereDenseL1.isClosed_and_interior_eq_empty n
  exact hc.isNowhereDense_iff.mpr hi

-- Hence the square-integrable classes form a meagre subset of `L¹([0,1])`.
example : IsMeagre (⋃ n : ℕ,
    {f : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) |
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ n}) := by
  refine isMeagre_iUnion fun n ↦ ?_
  obtain ⟨hc, hi⟩ := L2BallsNowhereDenseL1.isClosed_and_interior_eq_empty n
  exact (hc.isNowhereDense_iff.mpr hi).isMeagre
