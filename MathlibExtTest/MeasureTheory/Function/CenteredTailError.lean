/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.CenteredTailError
import Mathlib.MeasureTheory.Measure.Count

open Filter Set MeasureTheory
open scoped Topology ENNReal

-- The first term is one and all later terms are zero, so the initial error is exactly one.
example : centeredTailError (fun n : ℕ ↦ fun _ : Unit ↦ if n = 0 then (1 : ℝ) else 0) 0 () = 1 := by
  rw [centeredTailError]
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hk : k = 0 <;> simp [hk, Real.dist_eq]
  · exact le_iSup_of_le 1 (by norm_num [Real.dist_eq])

-- The error of a constant sequence vanishes, including at its initial index.
example (c : Bool → ℝ) (x : Bool) : centeredTailError (fun _ ↦ c) 0 x = 0 := by
  simp [centeredTailError]

-- On counting measure the Cauchy criterion holds at every point, even at a designated point.
example (f : ℕ → Bool → ℝ × ℝ)
    (h : ∀ a : ℝ, 0 < a →
      (⨅ n, Measure.count {x | ENNReal.ofReal a < centeredTailError f n x}) = 0) :
    CauchySeq (fun n ↦ f n false) :=
  Measure.ae_count_iff.mp (ae_cauchySeq_of_iInf_centeredTailError h) false

-- A Dirac mass suffices to recover a real limit at its atom.
example (f : ℕ → Bool → ℝ)
    (h : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ Measure.dirac true
      {x | ENNReal.ofReal a < centeredTailError f n x}) atTop (𝓝 0)) :
    ∃ c : ℝ, Tendsto (fun n ↦ f n true) atTop (𝓝 c) := by
  obtain ⟨g, _, hg⟩ := exists_measurable_limit_of_centeredTailError
    (fun _ ↦ Measurable.of_discrete) h
  exact ⟨g true, by simpa using hg⟩
