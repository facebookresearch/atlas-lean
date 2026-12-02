/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Conditional Kullback–Leibler divergence and measures with density on products

Mathlib's chain rule `InformationTheory.klDiv_compProd_eq_add` writes the conditional divergence
of two kernels `κ`, `η` under a measure `μ` as the divergence `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)` of two
composition-products. This file proves that it is the average of the pointwise divergences,

  `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ`,

for finite kernels between countably generated spaces (`klDiv_compProd_eq_lintegral`), an identity
in `[0, ∞]` with no integrability assumption; the value is `∞` exactly when the integrand is `∞`
on a set of positive measure, or the integral diverges. It also records that a measurable
equivalence leaves the divergence unchanged (`klDiv_map_measurableEquiv`).

The second part disintegrates a measure with density on a product: its first marginal
(`map_fst_withDensity_prod`, `map_snd_withDensity_prod`), a Markov kernel that agrees with a
family of densities wherever they have total mass one (`exists_isMarkovKernel_eq_withDensity`),
and the measure with density `F a * G a b` as the composition-product of the measure with
density `F` and such a kernel (`withDensity_compProd_eq_withDensity_prod`).
-/

public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

section WithDensity

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace MeasureTheory.Measure

-- The first marginal of a measure with density on a product has as density the integral of the
-- density over the second coordinate.
theorem map_fst_withDensity_prod (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν]
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ((μ.prod ν).withDensity F).map Prod.fst = μ.withDensity fun a => ∫⁻ b, F (a, b) ∂ν := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← Set.prod_univ, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hF.aemeasurable]

-- The second marginal of a measure with density on a product has as density the integral of the
-- density over the first coordinate.
theorem map_snd_withDensity_prod (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν]
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ((μ.prod ν).withDensity F).map Prod.snd = ν.withDensity fun b => ∫⁻ a, F (a, b) ∂μ := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs, ← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ hF.aemeasurable]

-- A measure with density `F` composed with a kernel that is almost everywhere the density kernel
-- `a ↦ ν.withDensity (G a)` is the measure with density `F a * G a b` on the product.
theorem withDensity_compProd_eq_withDensity_prod (μ : Measure α) [SFinite μ] (ν : Measure β)
    [SFinite ν] {F : α → ℝ≥0∞} (hF : Measurable F) {G : α → β → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) (hG_top : ∀ a b, G a b ≠ ∞)
    (κ : Kernel α β) [IsSFiniteKernel κ]
    (hκ : ∀ᵐ a ∂(μ.withDensity F), κ a = ν.withDensity (G a)) :
    (μ.withDensity F) ⊗ₘ κ = (μ.prod ν).withDensity fun p => F p.1 * G p.1 p.2 := by
  have : IsSFiniteKernel (Kernel.withDensity (Kernel.const α ν) G) :=
    Kernel.IsSFiniteKernel.withDensity _ hG_top
  have h : (μ.withDensity F) ⊗ₘ κ =
      (μ.withDensity F) ⊗ₘ (Kernel.withDensity (Kernel.const α ν) G) := by
    refine Measure.compProd_congr ?_
    filter_upwards [hκ] with a ha
    rw [ha, Kernel.withDensity_apply _ hG, Kernel.const_apply]
  rw [h, Measure.withDensity_compProd_withDensity hF hG, Measure.compProd_const]

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

-- A Markov kernel that agrees with `a ↦ ν.withDensity (G a)` at every `a` where `G a` has total
-- mass one.
theorem exists_isMarkovKernel_eq_withDensity [Nonempty β] (ν : Measure β) [SFinite ν]
    {G : α → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧
      ∀ a, ∫⁻ b, G a b ∂ν = 1 → κ a = ν.withDensity (G a) := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty β›
  set S : Set α := {a | ∫⁻ b, G a b ∂ν = 1} with hS_def
  have hS : MeasurableSet S := hG.lintegral_prod_right' (measurableSet_singleton 1)
  refine ⟨Kernel.piecewise hS (Kernel.withDensity (Kernel.const α ν) G)
    (Kernel.const α (Measure.dirac b₀)), ⟨fun a => ?_⟩, fun a ha => ?_⟩
  · by_cases ha : a ∈ S
    · simp only [Kernel.piecewise_apply, ha, ↓reduceIte, Kernel.withDensity_apply _ hG,
        Kernel.const_apply]
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact ha
    · simp only [Kernel.piecewise_apply, ha, ↓reduceIte, Kernel.const_apply]
      infer_instance
  · have ha' : a ∈ S := ha
    simp only [Kernel.piecewise_apply, ha', ↓reduceIte, Kernel.withDensity_apply _ hG,
      Kernel.const_apply]

end ProbabilityTheory.Kernel

end WithDensity

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

-- A measurable equivalence leaves the Kullback–Leibler divergence unchanged.
theorem klDiv_map_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_id] at h

-- The conditional Kullback–Leibler divergence `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)` is the `μ`-average of the
-- divergences `klDiv (κ a) (η a)`, an identity in `[0, ∞]`.
theorem klDiv_compProd_eq_lintegral [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β) [IsFiniteKernel κ]
    [IsFiniteKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · have hac' : ∀ᵐ a ∂μ, κ a ≪ η a := Measure.absolutelyContinuous_compProd_right_iff.mp hac
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
        = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
          rw [hp]
      _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂(η a) ∂μ := by
          rw [Measure.lintegral_compProd]
          exact (continuous_klFun.measurable.comp
            (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
      _ = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hac'] with a ha
          rw [klDiv_eq_lintegral_klFun_of_ac ha]
          refine lintegral_congr_ae ?_
          filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
          rw [hb]
  · rw [klDiv_of_not_ac hac]
    rw [Measure.absolutelyContinuous_compProd_right_iff] at hac
    symm
    rw [eq_top_iff]
    set S := {a | ¬ κ a ≪ η a} with hS_def
    have hS : MeasurableSet S := (Kernel.measurableSet_absolutelyContinuous κ η).compl
    have hμS : μ S ≠ 0 := by
      intro h
      exact hac (ae_iff.mpr (by simpa [hS_def] using h))
    calc ∞ = ∫⁻ a, S.indicator (fun _ => ∞) a ∂μ := by
          rw [lintegral_indicator_const hS, ENNReal.top_mul hμS]
      _ ≤ ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
          refine lintegral_mono fun a => ?_
          by_cases ha : a ∈ S
          · simp only [Set.indicator_of_mem ha]
            rw [klDiv_of_not_ac ha]
          · simp [Set.indicator_of_notMem ha]

end InformationTheory
