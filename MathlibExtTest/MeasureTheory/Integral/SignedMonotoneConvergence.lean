/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.SignedMonotoneConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory Set
open scoped ENNReal

-- A positive atom can have infinite height without an ambiguous difference.
example : HasExtendedLebesgueIntegral (fun _ : Unit ↦ (⊤ : EReal)) ⊤ (Measure.dirac ()) := by
  simpa using hasExtendedLebesgueIntegral_nonneg (Measure.dirac ())
    (measurable_const : Measurable (fun _ : Unit ↦ (∞ : ℝ≥0∞)))

-- Opposite infinities on two atoms give no value, rather than a totalized difference.
example : ¬ ∃ L : EReal, HasExtendedLebesgueIntegral (fun b : Bool ↦ if b then ⊤ else ⊥) L
    Measure.count := by
  rintro ⟨_, _, hfin, _⟩
  simp [lintegral_count, tsum_fintype, Fintype.sum_bool] at hfin
