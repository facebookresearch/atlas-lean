/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.DenseAtomicCDF
import Mathlib.NumberTheory.Real.Irrational

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal

-- A sampled atom is a discontinuity even if the enumeration repeats points.
example {d : ℕ → ℝ} (hd : DenseRange d) {w : ℕ → ℝ≥0∞} (hw : ∀ n, 0 < w n)
    (hs : ∑' n, w n = 1) :
    ¬ContinuousAt (cdf (Measure.sum fun n ↦ w n • dirac (d n))) (d 3) := by
  have H := (dense_atomic_cdf_strictMono_flat hd hw hs).2.2 (d 3)
  exact fun hc ↦ H.mp hc ⟨3, rfl⟩

-- Avoiding a given point makes the CDF continuous there, despite dense atoms nearby.
example {d : ℕ → ℝ} (hd : DenseRange d) (h0 : ∀ n, d n ≠ 0) {w : ℕ → ℝ≥0∞}
    (hw : ∀ n, 0 < w n) (hs : ∑' n, w n = 1) :
    ContinuousAt (cdf (Measure.sum fun n ↦ w n • dirac (d n))) 0 := by
  apply ((dense_atomic_cdf_strictMono_flat hd hw hs).2.2 0).mpr
  rintro ⟨n, hn⟩
  exact h0 n hn

-- The same increasing witness jumps at zero, is continuous at sqrt(2), and has zero derivative a.e.
example : ∃ f : ℝ → ℝ, f 0 < f 1 ∧ ¬ContinuousAt f 0 ∧ ContinuousAt f (Real.sqrt 2) ∧
    ∀ᵐ x : ℝ, HasDerivAt f 0 x := by
  obtain ⟨f, hstrict, _, hflat, hcont⟩ := exists_strictMono_ae_hasDerivAt_zero_rational_jumps
  refine ⟨f, hstrict zero_lt_one, ?_, (hcont _).mpr irrational_sqrt_two, hflat⟩
  exact fun hc ↦ (hcont 0).mp hc ⟨0, Rat.cast_zero⟩
