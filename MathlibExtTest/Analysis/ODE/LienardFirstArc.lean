/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.LienardFirstArc
import Mathlib.Tactic.NormNum

/-! # First-arc curvature tests -/

@[expose] public section

open LienardFirstArc Set

-- The harmonic oscillator's right semicircle of radius 5 has speed 4 at abscissa 3.
-- This tests the curvature formula independently of the large-height estimate.
example {q : ℝ → ℝ} (h : IsFirstArc (fun _ => 0) q 5) (hv : q 3 = 4) :
    deriv (deriv q) 3 = -25 / 64 := by
  rw [h.secondDeriv (differentiableAt_const _) (show (3 : ℝ) ∈ Ioo 0 5 by constructor <;> norm_num)]
  norm_num [hv]
