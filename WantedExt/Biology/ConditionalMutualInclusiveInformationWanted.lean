/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.MeasureConditionalMutualInformation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.Comp

/-! # Conditional mutual inclusive information -/

@[expose] public section

namespace WantedExt.Biology.ConditionalMutualInclusiveInformationWanted

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

/-- The mechanism of `Y` averaged against the unconditional marginal of `X`:
`q(y | z) = ∫ p(y | x', z) p_X(x') dx'`, interpreted as a probability kernel. -/
noncomputable def replacementY {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × (ℝ × ℝ))) [IsProbabilityMeasure μ] : Kernel Z ℝ :=
  (μ.map (fun u ↦ ((u.1, u.2.1), u.2.2))).condKernel ∘ₖ
    (Kernel.id ×ₖ Kernel.const Z μ.snd.fst)

/-- The symmetric mechanism `r(x | z) = ∫ p(x | y', z) p_Y(y') dy'`. -/
noncomputable def replacementX {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × (ℝ × ℝ))) [IsProbabilityMeasure μ] : Kernel Z ℝ :=
  (μ.map (fun u ↦ ((u.1, u.2.2), u.2.1))).condKernel ∘ₖ
    (Kernel.id ×ₖ Kernel.const Z μ.snd.snd)

noncomputable instance {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × (ℝ × ℝ))) [IsProbabilityMeasure μ] :
    IsMarkovKernel (replacementY μ) := by
  unfold replacementY
  infer_instance

noncomputable instance {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × (ℝ × ℝ))) [IsProbabilityMeasure μ] :
    IsMarkovKernel (replacementX μ) := by
  unfold replacementX
  infer_instance

/-- Deleting `X → Y` gives the joint density `p_XZ(x,z) q(y | z)`. -/
noncomputable def deleteXToY {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × (ℝ × ℝ))) [IsProbabilityMeasure μ] : Measure (Z × (ℝ × ℝ)) :=
  μ.fst ⊗ₘ (μ.condKernel.fst ×ₖ replacementY μ)

/-- Deleting `Y → X` gives the joint density `p_YZ(y,z) r(x | z)`. -/
noncomputable def deleteYToX {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × (ℝ × ℝ))) [IsProbabilityMeasure μ] : Measure (Z × (ℝ × ℝ)) :=
  μ.fst ⊗ₘ (replacementX μ ×ₖ μ.condKernel.snd)

/-- Conditional mutual inclusive information, in nats, with extended nonnegative values. -/
noncomputable def conditionalMutualInclusiveInformation {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (Z × (ℝ × ℝ))) [IsProbabilityMeasure μ] : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * (klDiv μ (deleteXToY μ) + klDiv μ (deleteYToX μ))

/-- Conditional mutual inclusive information of scalar real `X,Y`, conditioned on a real
vector `Z` of dimension `d ≥ 1`, decomposes into conditional mutual information and half of
each expected conditional KL correction. Its order is `d`. The joint law is a probability
measure with a measurable, strictly positive real density relative to Lebesgue measure.
Measurability and normalization make the page's density a probability distribution.

`conditionalMutualInformation` uses nats and the product of conditional marginals; when
finite, it is the expected log conditional-density ratio in the source. Extended values
retain infinite divergences without imposing log-integrability. Conditional laws and the
independence identities are understood almost everywhere with respect to the law of `Z`.
Independent replacement draws use unconditional parent marginals. If both parents are
independent of `Z`, the corrections vanish. With no conditioning variable, represented by
`Unit`, the definition reduces to the KL formulation of mutual information in nats.
The source's near-copy discussion is qualitative motivation, without a specified
approximation regime, and supplies no additional strict-positivity conclusion.

Source: X. Zhang, J. Zhao, J.-K. Hao, X.-M. Zhao and L. Chen,
"Conditional mutual inclusive information enables accurate quantification of associations
in gene regulatory networks", Nucleic Acids Research 43 (2015), e31,
Equations (5)–(10) and Theorem 1, https://doi.org/10.1093/nar/gku1315. -/
public theorem_wanted conditionalMutualInclusiveInformation_decomposition
    (d : ℕ) (hd : 1 ≤ d)
    (μ : Measure ((Fin d → ℝ) × (ℝ × ℝ))) [IsProbabilityMeasure μ]
    (p : ((Fin d → ℝ) × (ℝ × ℝ)) → ℝ) (hp : Measurable p)
    (hpositive : ∀ u, 0 < p u)
    (hdensity : μ = volume.withDensity (fun u ↦ ENNReal.ofReal (p u))) :
    conditionalMutualInclusiveInformation μ = conditionalMutualInformation μ +
      (2 : ℝ≥0∞)⁻¹ * (∫⁻ z, klDiv (μ.condKernel.snd z) (replacementY μ z) ∂μ.fst) +
      (2 : ℝ≥0∞)⁻¹ * (∫⁻ z, klDiv (μ.condKernel.fst z) (replacementX μ z) ∂μ.fst) ∧
    conditionalMutualInformation μ ≤ conditionalMutualInclusiveInformation μ ∧
    0 ≤ conditionalMutualInformation μ ∧
    ((IndepFun (fun u ↦ u.2.1) Prod.fst μ ∧
      IndepFun (fun u ↦ u.2.2) Prod.fst μ) →
      replacementY μ =ᵐ[μ.fst] μ.condKernel.snd ∧
      replacementX μ =ᵐ[μ.fst] μ.condKernel.fst ∧
      conditionalMutualInclusiveInformation μ = conditionalMutualInformation μ) ∧
    (∀ (ν : Measure (ℝ × ℝ)) (_hν : IsProbabilityMeasure ν),
      letI : IsProbabilityMeasure ν := _hν
      conditionalMutualInclusiveInformation
        (Measure.dirac () ⊗ₘ Kernel.const Unit ν) = klDiv ν (ν.fst.prod ν.snd))

end WantedExt.Biology.ConditionalMutualInclusiveInformationWanted
