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
  simp [lintegral_count, tsum_fintype] at hfin

-- Two integral values of the same function coincide.
example {L : EReal}
    (h : HasExtendedLebesgueIntegral (fun _ : Unit ↦ (⊤ : EReal)) L (Measure.dirac ())) : L = ⊤ := by
  have h' : HasExtendedLebesgueIntegral (fun _ : Unit ↦ (⊤ : EReal)) ⊤ (Measure.dirac ()) := by
    simpa using hasExtendedLebesgueIntegral_nonneg (Measure.dirac ())
      (measurable_const : Measurable (fun _ : Unit ↦ (∞ : ℝ≥0∞)))
  exact h.unique h'

-- An integrable real function has its real integral as signed value.
example : HasExtendedLebesgueIntegral (fun _ : Unit ↦ ((2 : ℝ) : EReal)) ((2 : ℝ) : EReal)
    (Measure.dirac ()) := by
  simpa using hasExtendedLebesgueIntegral_of_integrable (μ := Measure.dirac ())
    (g := fun _ : Unit ↦ (2 : ℝ)) measurable_const (integrable_const 2)

-- An increasing sequence with an integrable first term may have an infinite limit integral.
example : ∃ (F : Unit → EReal) (v : ℕ → EReal) (L : EReal),
    (∀ x, Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)) Filter.atTop (nhds (F x))) ∧
    (∀ n : ℕ, HasExtendedLebesgueIntegral (fun _ ↦ ((n : ℝ) : EReal)) (v n) (Measure.dirac ())) ∧
    HasExtendedLebesgueIntegral F L (Measure.dirac ()) ∧ Filter.Tendsto v Filter.atTop (nhds L) :=
  exists_tendsto_signed_integrals (f := fun n _ ↦ ((n : ℝ) : EReal)) (fun _ ↦ measurable_const)
    (Or.inl fun _ _ hij _ ↦ by simpa using hij) (by simp)
