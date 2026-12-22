/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.OptimalTransport.SchrodingerBridge

/-!
# Tests for the static and dynamic Schrödinger problems

Both values are at most the relative entropy of any admissible measure, an I-projection has the
least relative entropy on its set, and the static value against a coupling of the prescribed
marginals is `0`. The endpoint map is measurable, so the endpoint law of a path probability
measure is a probability measure.
-/

open MeasureTheory InformationTheory
open scoped ENNReal unitInterval

namespace MathlibExtTest.MeasureTheory.OptimalTransport.SchrodingerBridge

open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings)
open MathlibExt.MeasureTheory.OptimalTransport.SchrodingerBridge

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace E] [BorelSpace E] in
private theorem staticValue_le (μ₀ μ₁ : Measure E) (ρ : Measure (E × E))
    {π : Measure (E × E)} (hπ : π ∈ Couplings μ₀ μ₁) :
    staticValue μ₀ μ₁ ρ ≤ klDiv π ρ :=
  iInf₂_le π hπ

omit [BorelSpace E] in
private theorem dynamicValue_le (μ₀ μ₁ : Measure E) (R : Measure C(I, E))
    {P : Measure C(I, E)}
    (hP : IsProbabilityMeasure P ∧ P.map (fun ω => ω 0) = μ₀ ∧ P.map (fun ω => ω 1) = μ₁) :
    dynamicValue μ₀ μ₁ R ≤ klDiv P R :=
  iInf₂_le P hP

private theorem IsIProjection.klDiv_le {α : Type*} [MeasurableSpace α] {S : Set (Measure α)}
    {ν π ρ : Measure α} (hπ : IsIProjection S ν π) (hρ : ρ ∈ S) :
    klDiv π ν ≤ klDiv ρ ν := by
  rw [hπ.2.2]
  exact iInf₂_le ρ hρ

omit [TopologicalSpace E] [BorelSpace E] in
private theorem staticValue_eq_zero_of_mem (μ₀ μ₁ : Measure E) {ρ : Measure (E × E)}
    (hρ : ρ ∈ Couplings μ₀ μ₁) :
    staticValue μ₀ μ₁ ρ = 0 := by
  have : IsProbabilityMeasure ρ := hρ.1
  exact le_antisymm ((staticValue_le μ₀ μ₁ ρ hρ).trans_eq (klDiv_self ρ)) zero_le

private theorem measurable_endpoints : Measurable (endpoints : C(I, E) → E × E) :=
  (ContinuousMap.measurable_eval (0 : I)).prodMk (ContinuousMap.measurable_eval (1 : I))

private theorem isProbabilityMeasure_endpointLaw (R : Measure C(I, E)) [IsProbabilityMeasure R] :
    IsProbabilityMeasure (endpointLaw R) :=
  (Measure.isProbabilityMeasure_map_iff measurable_endpoints.aemeasurable).2 ‹_›

end MathlibExtTest.MeasureTheory.OptimalTransport.SchrodingerBridge
