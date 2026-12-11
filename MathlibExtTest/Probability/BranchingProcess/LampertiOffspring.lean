/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.LampertiOffspring
import MathlibExt.Probability.BranchingProcess.UnitRateExtinction

@[expose] public section

open MeasureTheory MathlibExt.Probability Set
open scoped ENNReal

-- The guaranteed survival of a single, never-dying line is represented by an atom at infinity.
example (t : ℝ) : BranchingTime.finiteCDF (Measure.dirac (⊤ : ℝ≥0∞)) t = 0 := by
  simp [BranchingTime.finiteCDF, Measure.real, Measure.dirac_apply, ENNReal.ofReal_ne_top]

-- A binary law has an integrable square and cannot have a genuinely Lamperti PGF.
example (μ C γ : ℝ) : ¬ HasLampertiPGF (Measure.dirac (2 : ℕ)) μ C γ := by
  intro h
  exact h.not_integrable_sq (integrable_dirac (by finiteness))
