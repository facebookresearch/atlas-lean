/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.EndpointHolderEquality
import Mathlib.MeasureTheory.Measure.Count

open Set MeasureTheory Filter
open scoped ENNReal

-- With zero weight the equality imposes no condition on a bounded factor.
example (g : Bool → ℝ) (hg : ∀ x, g x ∈ Icc 0 2) :
    (∫ x, (0 : ℝ) * g x ∂Measure.count) = (∫ _ : Bool, (0 : ℝ) ∂Measure.count) * 2 :=
  (integral_weight_mul_eq_bound_iff (w := fun _ : Bool ↦ 0) (g := g) (integrable_zero _ _ _)
    (ae_of_all _ fun _ ↦ le_rfl) Measurable.of_discrete.aemeasurable (ae_of_all _ hg)).mpr
    (ae_of_all _ fun _ hz ↦ (hz rfl).elim)

-- A constant weight at a point mass forces that point's value to equal the chosen upper bound.
example (g : Bool → ℝ) (hg : ∀ b, g b ∈ Icc 0 2)
    (he : (∫ x, (1 : ℝ) * g x ∂Measure.dirac true) =
      (∫ _ : Bool, (1 : ℝ) ∂Measure.dirac true) * 2) :
    g true = 2 := by
  have hh := (integral_weight_mul_eq_bound_iff (w := fun _ : Bool ↦ 1) (g := g) (integrable_const 1)
    (ae_of_all _ fun _ ↦ zero_le_one) Measurable.of_discrete.aemeasurable (ae_of_all _ hg)).mp he
  simpa using hh

-- At a point mass the forward implication detects the magnitude at its atom, even for complex h.
example (h : Bool → ℂ) (hb : eLpNormEssSup h (Measure.dirac false) ≠ ∞)
    (he : lpNorm (fun x ↦ (1 : ℂ) * h x) 1 (Measure.dirac false) =
      lpNorm (fun _ : Bool ↦ (1 : ℂ)) 1 (Measure.dirac false) * lpNorm h ∞ (Measure.dirac false)) :
    ‖h false‖ = lpNorm h ∞ (Measure.dirac false) := by
  have hh := (lpNorm_mul_eq_one_mul_top_iff (f := fun _ : Bool ↦ (1 : ℂ)) measurable_const
    Measurable.of_discrete (by simp) hb).mp he
  simpa using hh

-- For a zero first factor the reverse implication requires no pointwise attainment.
example (μ : Measure Bool) (h : Bool → ℝ) (hb : eLpNormEssSup h μ ≠ ∞) :
    lpNorm (fun x ↦ (0 : ℝ) * h x) 1 μ = lpNorm (fun _ : Bool ↦ (0 : ℝ)) 1 μ * lpNorm h ∞ μ :=
  (lpNorm_mul_eq_one_mul_top_iff measurable_const Measurable.of_discrete (by simp) hb).mpr
    (ae_of_all _ fun _ hz ↦ (hz rfl).elim)

-- Under counting measure a strict inequality requires a genuine point of strict loss.
example {f h : Bool → ℝ} (hf : MemLp f 1 Measure.count) (hh : MemLp h ∞ Measure.count)
    (hlt : lpNorm (fun x ↦ f x * h x) 1 Measure.count <
      lpNorm f 1 Measure.count * lpNorm h ∞ Measure.count) :
    ∃ b, f b ≠ 0 ∧ ‖h b‖ < lpNorm h ∞ Measure.count :=
  nonempty_of_measure_ne_zero ((lpNorm_mul_lt_one_mul_top_iff hf hh).mp hlt).ne'

-- Conversely a single deficient point carrying nonzero weight is enough for a strict drop.
example {f h : Bool → ℝ} (hf : MemLp f 1 Measure.count) (hh : MemLp h ∞ Measure.count)
    (hf0 : f false ≠ 0) (hlo : ‖h false‖ < lpNorm h ∞ Measure.count) :
    lpNorm (fun x ↦ f x * h x) 1 Measure.count <
      lpNorm f 1 Measure.count * lpNorm h ∞ Measure.count := by
  apply (lpNorm_mul_lt_one_mul_top_iff hf hh).mpr
  have h := measure_mono (μ := Measure.count) (singleton_subset_iff.mpr ⟨hf0, hlo⟩ :
    {false} ⊆ {b | f b ≠ 0 ∧ ‖h b‖ < lpNorm h ∞ Measure.count})
  exact lt_of_lt_of_le (by simp) h
