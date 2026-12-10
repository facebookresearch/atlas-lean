/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Delegation.DelegationSetsAndBiases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace DomainsTest.Economics.Delegation.DelegationSetsAndBiases

open _root_.Economics

open Set MeasureTheory

variable {μ : Measure ℝ} {f yP : ℝ → ℝ}
  {vA : ℝ → ℝ → ℝ} {α β yLower yUpper : ℝ}
  (hβ : 0 < β) (hY : yLower ≤ yUpper)
  (hf : AbsolutelyContinuousOnInterval f 0 1)
  (hfPositive : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < f θ)
  (hμ : μ = (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun θ => ENNReal.ofReal (f θ)))
  (hyP : ContinuousOn yP (Icc (0 : ℝ) 1))
  (hyPRange : ∀ θ ∈ Icc (0 : ℝ) 1, yP θ ∈ Icc yLower yUpper)
  (hyARange : ∀ θ ∈ Icc (0 : ℝ) 1, agentPreferredDecision α β θ ∈ Icc yLower yUpper)
  (hvA : ∀ θ ∈ Icc (0 : ℝ) 1,
    StrictAntiOn (fun t => vA t θ) (Ici (0 : ℝ)) ∧ ∀ t : ℝ, vA (-t) θ = vA t θ)

/-- The preferred decision is affine in the state. -/
theorem agentPreferredDecision_unfold (θ : ℝ) :
    agentPreferredDecision α β θ = α + β * θ := rfl

/-- Ground check: `2 + 3 * 4 = 14`. -/
theorem agentPreferredDecision_ground : agentPreferredDecision 2 3 4 = 14 := by
  simp only [agentPreferredDecision]; norm_num

/-- The principal's quadratic loss unfolds. -/
theorem principalUtility_unfold (y θ : ℝ) :
    principalUtility yP y θ = -(y - yP θ) ^ 2 := rfl

/-- Ground check: `-(3 - 1) ^ 2 = -4`. -/
theorem principalUtility_ground : principalUtility (fun _ => 1) 3 0 = -4 := by
  simp only [principalUtility]; norm_num

/-- The agent's utility recenters the decision at the preferred one. -/
theorem agentUtility_unfold (y θ : ℝ) :
    agentUtility vA α β y θ = vA (y - agentPreferredDecision α β θ) θ := rfl

/-- The conditional mean integrates against the normalized restriction. -/
theorem conditionalPrincipalMean_unfold (A : Set ℝ) :
    conditionalPrincipalMean μ yP A = ∫ z, yP z ∂ProbabilityTheory.cond μ A := rfl

/-- The prior CDF is the mass of `(-∞, θ]`. -/
theorem priorCDF_unfold (θ : ℝ) : priorCDF μ θ = μ.real (Iic θ) := rfl

/-- The uninformed benchmark integrates the principal's ideal decision. -/
theorem uninformedDecision_unfold : uninformedDecision μ yP = ∫ θ, yP θ ∂μ := rfl

/-- The best-uninformed-decision predicate unfolds to membership plus loss minimization. -/
theorem bestUninformedDecision_unfold (Y : Set ℝ) (y : ℝ) :
    bestUninformedDecision μ yP Y y ↔
      y ∈ Y ∧ IsMinOn (fun t => ∫ θ, (t - yP θ) ^ 2 ∂μ) Y y := Iff.rfl

/-- The delegation payoff integrates principal utility along the response. -/
theorem delegationPayoff_unfold (g : ℝ → ℝ) :
    delegationPayoff μ yP g = ∫ θ, principalUtility yP (g θ) θ ∂μ := rfl

/-- An admissible response is measurable with integrable utility and pointwise optimal. -/
theorem delegationResponse_unfold (D : Set ℝ) (g : ℝ → ℝ) :
    delegationResponse μ yP vA α β D g ↔
      Measurable g ∧ Integrable (fun θ => principalUtility yP (g θ) θ) μ ∧
        ∀ θ ∈ Icc (0 : ℝ) 1,
          g θ ∈ D ∧ IsMaxOn (fun y => agentUtility vA α β y θ) D (g θ) := Iff.rfl

/-- An optimal set is admissible with a payoff-dominating response. -/
theorem optimalDelegationSet_unfold (isDelegationSet : Set ℝ → Prop) (D : Set ℝ) :
    optimalDelegationSet μ yP vA α β isDelegationSet D ↔
      isDelegationSet D ∧ ∃ g : ℝ → ℝ,
        delegationResponse μ yP vA α β D g ∧
          ∀ (D' : Set ℝ) (g' : ℝ → ℝ), isDelegationSet D' →
            delegationResponse μ yP vA α β D' g' →
              delegationPayoff μ yP g' ≤ delegationPayoff μ yP g := Iff.rfl

/-- Minimal alignment by conditional means unfolds to the sandwich at some interior state. -/
theorem minimalAlignmentByConditionalMeans_unfold :
    minimalAlignmentByConditionalMeans μ yP α β ↔
      ∃ θ ∈ Ioo (0 : ℝ) 1,
        conditionalPrincipalMean μ yP (Iic θ) < agentPreferredDecision α β θ ∧
          agentPreferredDecision α β θ < conditionalPrincipalMean μ yP (Ici θ) := Iff.rfl

variable [IsProbabilityMeasure μ]

noncomputable def d : DelegationSetsAndBiases :=
  (delegationSetsBackwardBiasAndForwardBias μ f yP vA α β yLower yUpper
    hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).val

/-- Delegation sets are the nonempty compact subsets of `Y`. -/
theorem delegationSet_spec (D : Set ℝ) :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).delegationSet D ↔
      D.Nonempty ∧ IsCompact D ∧ D ⊆ Icc yLower yUpper := Iff.rfl

/-- The benchmark is the uninformed decision. -/
theorem uninformedBenchmark_spec :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).uninformedBenchmark =
      uninformedDecision μ yP := rfl

/-- The best-decision predicate is the expected-loss minimizer over `Y`. -/
theorem bestDecision_spec (y : ℝ) :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).bestUninformedDecision y ↔
      bestUninformedDecision μ yP (Icc yLower yUpper) y := Iff.rfl

/-- The backward bias at a state: `T(θ) = F(θ) (yA θ - E[yP | z ≤ θ])`. -/
theorem backwardBias_spec (θ : ℝ) :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).backwardBias θ =
      priorCDF μ θ * (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Iic θ)) :=
  rfl

/-- The forward bias at a state: `S(θ) = (1 - F(θ)) (yA θ - E[yP | z ≥ θ])`. -/
theorem forwardBias_spec (θ : ℝ) :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).forwardBias θ =
      (1 - priorCDF μ θ) *
        (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Ici θ)) := rfl

/-- Delegation is valuable exactly for a two-decision set with a strictly better response. -/
theorem valuable_spec :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).valuable ↔
      ∃ (D : Set ℝ) (g : ℝ → ℝ),
        (D.Nonempty ∧ IsCompact D ∧ D ⊆ Icc yLower yUpper) ∧
          (∃ a ∈ D, ∃ b ∈ D, a ≠ b) ∧ delegationResponse μ yP vA α β D g ∧
            delegationPayoff μ yP (fun _ => uninformedDecision μ yP) < delegationPayoff μ yP g :=
  Iff.rfl

/-- Minimal alignment is a sign change of the biases at an interior state. -/
theorem minimallyAligned_spec :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).minimallyAligned ↔
      ∃ θ ∈ Ioo (0 : ℝ) 1,
        0 < priorCDF μ θ * (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Iic θ)) ∧
          (1 - priorCDF μ θ) *
            (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Ici θ)) < 0 := Iff.rfl

/-- Conditional alignment is the conditional-mean sandwich. -/
theorem conditionalAlignment_spec :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).conditionalAlignment ↔
      minimalAlignmentByConditionalMeans μ yP α β := Iff.rfl

/-- Threshold optimality is an optimal nondegenerate interval strictly inside `(α, α + β)`. -/
theorem thresholdOptimal_spec :
    (d hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).thresholdOptimal ↔
      ∃ l u : ℝ, α < l ∧ l < u ∧ u < α + β ∧
        optimalDelegationSet μ yP vA α β
          (fun D => D.Nonempty ∧ IsCompact D ∧ D ⊆ Icc yLower yUpper) (Icc l u) := Iff.rfl

end DomainsTest.Economics.Delegation.DelegationSetsAndBiases
