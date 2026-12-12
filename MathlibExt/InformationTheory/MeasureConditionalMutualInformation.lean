/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The conditional information definition adapts:
`lean/ComparatorChallenges/GaussianReplacement.lean` (lines 96–103) and
`lean/ComparatorChallenges/PosteriorReplicas.lean` (lines 74–77, 258–262),
in openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6.
Licensed under the Apache License, Version 2.0 (see `lean/LICENSE` in openai/math).
Authors: OpenAI (project attribution in `lean/formalization.yaml` at the cited revision).
File-history author: Anonymous. No copyright holder is stated in either cited source file
or in the pinned repository's license files.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Measure-theoretic conditional mutual information

The conditioning space is merely measurable and the paired spaces are standard Borel.
For a finite measure the KL comparison uses the same conditioning marginal and the product
of the two conditional marginals. Its value scales with mass, and it is the conditional
mutual information in nats when the joint law is a probability measure.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InformationTheory

section Kernel

variable {Z A B : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]

/-- Replacing either factor kernel by an almost-everywhere equal s-finite kernel leaves its
product with the other factor unchanged after composition with the base measure. -/
theorem compProd_prod_congr {μ : Measure Z} {κA ηA : Kernel Z A} {κB ηB : Kernel Z B}
    [IsSFiniteKernel κA] [IsSFiniteKernel ηA] [IsSFiniteKernel κB] [IsSFiniteKernel ηB]
    (hA : κA =ᵐ[μ] ηA) (hB : κB =ᵐ[μ] ηB) :
    μ ⊗ₘ (κA ×ₖ κB) = μ ⊗ₘ (ηA ×ₖ ηB) := by
  apply Measure.compProd_congr
  filter_upwards [hA, hB] with z hzA hzB
  rw [Kernel.prod_apply, Kernel.prod_apply, hzA, hzB]

/-- Almost-everywhere equal joint kernels give the same composition-product after taking
products of their respective marginals. -/
theorem compProd_prod_marginals_congr {μ : Measure Z} {κ η : Kernel Z (A × B)}
    [IsSFiniteKernel κ] [IsSFiniteKernel η] (h : κ =ᵐ[μ] η) :
    μ ⊗ₘ (κ.fst ×ₖ κ.snd) = μ ⊗ₘ (η.fst ×ₖ η.snd) := by
  apply compProd_prod_congr
  · filter_upwards [h] with z hz
    rw [Kernel.fst_apply, Kernel.fst_apply, hz]
  · filter_upwards [h] with z hz
    rw [Kernel.snd_apply, Kernel.snd_apply, hz]

variable [StandardBorelSpace A] [StandardBorelSpace B]

/-- The extended KL divergence from the joint law to the composition-product of its
conditioning marginal and the product of its two conditional marginals. For a probability
law this is conditional mutual information in nats. For a finite law it is unnormalized:
scaling the law by `c : ℝ≥0` scales this value by `c`. The empty pair space has value zero. -/
@[expose] noncomputable def conditionalMutualInformation
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q] : ℝ≥0∞ := by
  classical
  exact if h : Nonempty (A × B) then
    letI : Nonempty (A × B) := h
    InformationTheory.klDiv Q (Q.fst ⊗ₘ (Q.condKernel.fst ×ₖ Q.condKernel.snd))
  else 0

/-- Conditional information is zero when there are no pairs. -/
theorem conditionalMutualInformation_of_isEmpty
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q] [IsEmpty (A × B)] :
    conditionalMutualInformation Q = 0 := by
  have h : ¬ Nonempty (A × B) := fun ⟨p⟩ ↦ isEmptyElim p
  simp only [conditionalMutualInformation, dite_eq_right h]

variable [Nonempty (A × B)]

/-- On a nonempty pair space the definition uses the two marginals of Mathlib's
conditional kernel. -/
theorem conditionalMutualInformation_eq_klDiv
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q] :
    conditionalMutualInformation Q =
      InformationTheory.klDiv Q (Q.fst ⊗ₘ (Q.condKernel.fst ×ₖ Q.condKernel.snd)) := by
  simp only [conditionalMutualInformation, dite_eq_left (inferInstance : Nonempty (A × B))]

/-- For a finite law (in particular a probability law), the conditional information is
unchanged by replacing its marginal kernels on a `Q.fst`-null set. -/
theorem conditionalMutualInformation_eq_klDiv_of_ae_eq
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q]
    (κA : Kernel Z A) (κB : Kernel Z B) [IsSFiniteKernel κA] [IsSFiniteKernel κB]
    (hA : Q.condKernel.fst =ᵐ[Q.fst] κA) (hB : Q.condKernel.snd =ᵐ[Q.fst] κB) :
    conditionalMutualInformation Q = InformationTheory.klDiv Q (Q.fst ⊗ₘ (κA ×ₖ κB)) := by
  rw [conditionalMutualInformation_eq_klDiv Q, compProd_prod_congr hA hB]

/-- Any finite disintegration of `Q` can be used instead of the chosen conditional kernel. -/
theorem conditionalMutualInformation_eq_klDiv_of_disintegration
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q]
    (κ : Kernel Z (A × B)) [IsFiniteKernel κ] (hκ : Q = Q.fst ⊗ₘ κ) :
    conditionalMutualInformation Q =
      InformationTheory.klDiv Q (Q.fst ⊗ₘ (κ.fst ×ₖ κ.snd)) := by
  have h : κ =ᵐ[Q.fst] Q.condKernel := eq_condKernel_of_measure_eq_compProd κ hκ
  rw [conditionalMutualInformation_eq_klDiv Q, compProd_prod_marginals_congr h.symm]

end Kernel

section Scaling

variable {Z A B : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
  [StandardBorelSpace A] [StandardBorelSpace B]

/-- Scaling a finite joint law scales its unnormalized conditional information by the
same factor, including when the factor is zero. -/
theorem conditionalMutualInformation_smul (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q]
    (c : ℝ≥0) :
    conditionalMutualInformation (c • Q) = c * conditionalMutualInformation Q := by
  classical
  by_cases h : Nonempty (A × B)
  · let : Nonempty (A × B) := h
    have hfst : (c • Q).fst = c • Q.fst :=
      Measure.map_smul c measurable_fst.aemeasurable
    have hscale (κ : Kernel Z (A × B)) [IsSFiniteKernel κ] :
        (c • Q.fst) ⊗ₘ κ = c • (Q.fst ⊗ₘ κ) :=
      Measure.compProd_smul_left (c : ℝ≥0∞)
    have hd : c • Q = (c • Q).fst ⊗ₘ Q.condKernel := by
      rw [hfst, hscale, Q.disintegrate Q.condKernel]
    rw [conditionalMutualInformation_eq_klDiv_of_disintegration _ _ hd,
      conditionalMutualInformation_eq_klDiv Q, hfst, hscale, klDiv_smul_same]
  · let : IsEmpty (A × B) := not_nonempty_iff.mp h
    simp [conditionalMutualInformation_of_isEmpty]

end Scaling

end InformationTheory
