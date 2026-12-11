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
  simp [BranchingTime.finiteCDF, Measure.real, ENNReal.ofReal_ne_top]

-- A binary law has an integrable square and cannot have a genuinely Lamperti PGF.
example (μ C γ : ℝ) : ¬ HasLampertiPGF (Measure.dirac (2 : ℕ)) μ C γ := by
  intro h
  exact h.not_integrable_sq (integrable_dirac (by finiteness))

-- The finite-mean premise for the marked tree is automatic, despite the infinite second moment.
example {ν : Measure ℕ} [IsProbabilityMeasure ν] {μ C γ : ℝ} (h : HasLampertiPGF ν μ C γ) :
    GaltonWatson.mean ν ≠ ⊤ := by
  rw [h.mean_eq]
  exact ENNReal.ofReal_ne_top
