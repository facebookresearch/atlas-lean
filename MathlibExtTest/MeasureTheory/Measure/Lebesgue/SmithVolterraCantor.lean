/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.SmithVolterraCantor

/-! # First two middle gaps in the Smith–Volterra–Cantor construction -/

open Set SmithVolterraCantor

example : (1 / 2 : ℝ) ∉ carrier := by
  intro h
  have h₁ := mem_iInter.mp h 1
  norm_num [stage, width] at h₁

example : (3 / 16 : ℝ) ∉ carrier := by
  intro h
  have h₂ := mem_iInter.mp h 2
  norm_num [stage, width] at h₂
