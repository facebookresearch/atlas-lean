/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.ODE.Lorenz

/-! # Tests for the Lorenz system -/

open MathlibExt.Analysis.ODE.Lorenz
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- Check each component at a point with distinct nonzero coordinates and parameters.
example : vectorField 3 5 7 (by norm_num) (by norm_num) (by norm_num)
    (WithLp.toLp 2 ![1, 2, 4]) = WithLp.toLp 2 ![3, -1, -26] := by
  ext i
  fin_cases i <;> norm_num [vectorField, PiLp.toLp_apply]

-- The Fréchet derivative condition is the usual derivative of a real-time curve.
example (σ r b : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (u : ℝ → E 3) (t : ℝ) :
    SatisfiesAt σ r b hσ hr hb u t ↔ HasDerivAt u (vectorField σ r b hσ hr hb (u t)) t :=
  Iff.rfl
