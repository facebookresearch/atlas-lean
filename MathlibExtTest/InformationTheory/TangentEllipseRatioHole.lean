/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TangentEllipseRatioHole
import Mathlib.Tactic

open InformationTheory

-- This ellipse contains the origin, but slope one has no genuine ratio witness.
example (t : ℝ) : (∃ d : ℝ,d≠0 ∧ (t*d-1)^2-2*(t*d-1)*d+2*d^2≤1) ↔ t≠1 := by
  have h := (tangent_ellipse_ratio_hole 2 1 1 1 0 (by norm_num) (by norm_num)
    (Or.inl (by norm_num))).2.2.2.1 (by norm_num) t
  convert h using 1 <;> norm_num
