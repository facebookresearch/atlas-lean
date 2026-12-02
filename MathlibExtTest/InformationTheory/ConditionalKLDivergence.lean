/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalKLDivergence
import MathlibExt.InformationTheory.ReferenceOutputKL
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Tests for the conditional Kullback–Leibler divergence and the disintegration of measures with
density.

* With constant kernels the conditional divergence is the divergence of the two kernel values,
  scaled by the mass of the base measure; with equal kernels it is zero; and it agrees with
  Mathlib's chain rule, where the pointwise divergences are those of the kernels.
* The swap of coordinates, as a measurable equivalence, recovers the repository's
  `klDiv_map_swap`.
* The marginal of a product density is the first factor times the mass of the second.
* A kernel built from the standard normal density, which has total mass one everywhere, is the
  standard Gaussian law at every point.
-/

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace MathlibExtTest.InformationTheory.ConditionalKLDivergence

/-- Constant kernels: the conditional divergence is `μ univ` times the divergence of their values. -/
example {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (ν₁ ν₂ : Measure ℝ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    klDiv (μ ⊗ₘ Kernel.const α ν₁) (μ ⊗ₘ Kernel.const α ν₂) = μ Set.univ * klDiv ν₁ ν₂ := by
  rw [klDiv_compProd_eq_lintegral]
  simp [mul_comm]

/-- Equal kernels: the conditional divergence vanishes. -/
example {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α ℝ)
    [IsFiniteKernel κ] : ∫⁻ a, klDiv (κ a) (κ a) ∂μ = 0 := by
  rw [← klDiv_compProd_eq_lintegral, klDiv_self]

/-- With Mathlib's chain rule, the divergence of two composition-products splits into the
divergence of the base measures and the average of the pointwise divergences. -/
example {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_eq_lintegral]

/-- The swap of coordinates recovers `klDiv_map_swap`. -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ ν : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map MeasurableEquiv.prodComm) (ν.map MeasurableEquiv.prodComm) =
      klDiv (μ.map Prod.swap) (ν.map Prod.swap) := by
  rw [klDiv_map_measurableEquiv, MathlibExt.InformationTheory.ReferenceOutputKL.klDiv_map_swap]

/-- The first marginal of a product density. -/
example (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    ((volume.prod volume).withDensity fun p : ℝ × ℝ => f p.1 * g p.2).map Prod.fst =
      volume.withDensity fun x => f x * ∫⁻ y, g y := by
  have hF : Measurable fun p : ℝ × ℝ => f p.1 * g p.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [Measure.map_fst_withDensity_prod _ _ hF]
  congr 1
  funext x
  simp only
  exact lintegral_const_mul _ hg

/-- A kernel built from the standard normal density is the standard Gaussian law everywhere. -/
example : ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ∀ a, κ a = gaussianReal 0 1 := by
  have hG : Measurable (Function.uncurry fun (_ : ℝ) (b : ℝ) => gaussianPDF 0 1 b) :=
    (measurable_gaussianPDF 0 1).comp measurable_snd
  obtain ⟨κ, hκ, heq⟩ := Kernel.exists_isMarkovKernel_eq_withDensity (volume : Measure ℝ) hG
  refine ⟨κ, hκ, fun a => ?_⟩
  rw [heq a (lintegral_gaussianPDF_eq_one 0 one_ne_zero), gaussianReal_of_var_ne_zero 0 one_ne_zero]

end MathlibExtTest.InformationTheory.ConditionalKLDivergence
