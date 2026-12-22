/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Disintegration at a marked passage time

First condition on the pair consisting of a time and its mark, then disintegrate the mark
conditionally on the time. No independence of the mark and the time is needed.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-- **Renewal decomposition on a time window.**
Assume `μ` is a finite measure, and the mark and observation spaces are nonempty standard Borel.
Assume the time `T` and mark `Z` are measurable and the observation `Y` is a.e. measurable.
Assume `w` is a measurable time window and `a` a measurable observation set.
Assume `Y ∈ a` implies `T ∈ w`.
Assume `κ` agrees almost everywhere with the conditional law of `Y` given `(T,Z)` for their
joint law restricted to `w × univ`. Then the mass of `Y ∈ a` is the integral over `w`
of the `κ`-mass of `a`, averaged against the conditional mark law given each time.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 1, equations (5) and (7), and equation (18); the measurable-window form is derived here. -/
theorem measure_preimage_eq_setLIntegral_marked {Ω ι M E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSpace M] [StandardBorelSpace M]
    [Nonempty M] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → ι} {Z : Ω → M} {Y : Ω → E}
    {κ : Kernel (ι × M) E} {w : Set ι} {a : Set E}
    (hT : Measurable T) (hZ : Measurable Z) (hY : AEMeasurable Y μ)
    (hw : MeasurableSet w) (ha : MeasurableSet a) (hit : Y ⁻¹' a ⊆ T ⁻¹' w)
    (restart : condDistrib Y (fun ω => (T ω, Z ω)) μ
      =ᵐ[(μ.map fun ω => (T ω, Z ω)).restrict (w ×ˢ univ)] κ) :
    μ (Y ⁻¹' a) = ∫⁻ s in w, ∫⁻ z, κ (s, z) a ∂condDistrib Z T μ s ∂μ.map T := by
  let J (ω : Ω) := (T ω, Z ω)
  have hJ : Measurable J := hT.prodMk hZ
  have hwin : MeasurableSet (w ×ˢ (univ : Set M)) := hw.prod MeasurableSet.univ
  have he : J ⁻¹' (w ×ˢ univ) ∩ Y ⁻¹' a = Y ⁻¹' a :=
    inter_eq_right.mpr fun ω hω => ⟨hit hω, mem_univ _⟩
  calc
    μ (Y ⁻¹' a) = ∫⁻ p in w ×ˢ univ, condDistrib Y J μ p a ∂μ.map J := by
      rw [setLIntegral_map hwin (Kernel.measurable_coe _ ha) hJ,
        setLIntegral_preimage_condDistrib hJ hY ha hwin, he]
    _ = ∫⁻ p in w ×ˢ univ, κ p a ∂μ.map J :=
      lintegral_congr_ae (restart.mono fun _ h => congrArg (fun ν : Measure E => ν a) h)
    _ = _ := by
      rw [show μ.map J = (μ.map T) ⊗ₘ condDistrib Z T μ from
        (compProd_map_condDistrib hT.aemeasurable hZ.aemeasurable).symm,
        Measure.setLIntegral_compProd (Kernel.measurable_coe κ ha) hw MeasurableSet.univ]
      simp

end ProbabilityTheory
