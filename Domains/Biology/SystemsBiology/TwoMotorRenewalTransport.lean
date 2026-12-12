/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Ring

/-! # Which motor reattaches in a two-motor transport cycle? -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace TwoMotorRenewalTransport

private noncomputable def mix (p : unitInterval) (a b : Measure ℝ) : Measure ℝ :=
  unitInterval.toNNReal p • a + unitInterval.toNNReal (σ p) • b

private theorem integrable_mix {a b : Measure ℝ} {f : ℝ → ℝ} (p : unitInterval)
    (ha : Integrable f a) (hb : Integrable f b) : Integrable f (mix p a b) :=
  ha.smul_measure_nnreal.add_measure hb.smul_measure_nnreal

private theorem integral_mix {a b : Measure ℝ} {f : ℝ → ℝ} (p : unitInterval)
    (ha : Integrable f a) (hb : Integrable f b) :
    ∫ x, f x ∂mix p a b = p * (∫ x, f x ∂a) + (1 - (p : ℝ)) * (∫ x, f x ∂b) := by
  rw [mix, integral_add_measure ha.smul_measure_nnreal hb.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

/-- With probability `p` motor one detaches first, otherwise motor two does. In branch `i`
the motor reattaches with probability `qᵢ`, causing a centered Gaussian displacement of variance
`sᵢ`; complete detachment causes displacement zero at that transition. The law is the mixture
with weights `p*q₁`, `(1-p)*q₂`, and the remaining mass at zero. Here `p`, `q₁`, `q₂` lie in
`[0,1]`, and both Gaussian variances are nonnegative.

Sources:
- Klobusicky, Fricks and Kramer, [§4.3.3–4.4, (57)–(61)](https://arxiv.org/abs/2007.02169).
  The branch variances there are the two reciprocal stiffness ratios divided by four. -/
noncomputable def reattachmentJumpLaw (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) : Measure ℝ :=
  unitInterval.toNNReal p •
      (unitInterval.toNNReal q₁ • gaussianReal 0 s₁ + unitInterval.toNNReal (σ q₁) •
        Measure.dirac 0) +
    unitInterval.toNNReal (σ p) •
      (unitInterval.toNNReal q₂ • gaussianReal 0 s₂ + unitInterval.toNNReal (σ q₂) •
        Measure.dirac 0)

/-- For first-detachment probability `p`, branch return probabilities `q₁,q₂` in `[0,1]`
and nonnegative branch variances `s₁,s₂`, the unconditional reattachment jump law has mass one.

Sources:
- Klobusicky, Fricks and Kramer, [§4.4, (58), (61)](https://arxiv.org/abs/2007.02169). -/
instance isProbabilityMeasure_reattachmentJumpLaw (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) :
    IsProbabilityMeasure (reattachmentJumpLaw p q₁ q₂ s₁ s₂) := by
  unfold reattachmentJumpLaw
  infer_instance

private theorem integrate_jump {f : ℝ → ℝ} (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0)
    (h₁ : Integrable f (gaussianReal 0 s₁)) (h₂ : Integrable f (gaussianReal 0 s₂))
    (hz : f 0 = 0) :
    ∫ x, f x ∂reattachmentJumpLaw p q₁ q₂ s₁ s₂ =
      p * (q₁ * ∫ x, f x ∂gaussianReal 0 s₁) +
        (1 - (p : ℝ)) * (q₂ * ∫ x, f x ∂gaussianReal 0 s₂) := by
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  change (∫ x, f x ∂mix p (mix q₁ (gaussianReal 0 s₁) (Measure.dirac 0))
    (mix q₂ (gaussianReal 0 s₂) (Measure.dirac 0))) = _
  rw [integral_mix p (integrable_mix q₁ h₁ hd) (integrable_mix q₂ h₂ hd),
    integral_mix q₁ h₁ hd, integral_mix q₂ h₂ hd, integral_dirac, hz]
  ring

/-- For first-detachment probability `p` and branch return probabilities `q₁,q₂` in `[0,1]`,
with centered Gaussian reattachment jumps of nonnegative variances `s₁,s₂` and zero jump upon
complete detachment, the unconditional jump has mean zero and variance
`p*q₁*s₁ + (1-p)*q₂*s₂`.

Sources:
- Klobusicky, Fricks and Kramer, [§4.3.3–4.4, (57)–(61)](https://arxiv.org/abs/2007.02169).
  The moment identity is derived here by conditioning on the identity of the detached motor. -/
theorem reattachmentJump_moments (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) :
    (∫ x, x ∂reattachmentJumpLaw p q₁ q₂ s₁ s₂) = 0 ∧
      Var[id; reattachmentJumpLaw p q₁ q₂ s₁ s₂] =
        (p : ℝ) * q₁ * s₁ + (1 - (p : ℝ)) * q₂ * s₂ := by
  have hL (s : ℝ≥0) : MemLp id 2 (gaussianReal 0 s) := memLp_id_gaussianReal' 2 (by simp)
  have h₀ := integrate_jump (f := id) p q₁ q₂ s₁ s₂ ((hL s₁).integrable (by norm_num))
    ((hL s₂).integrable (by norm_num)) rfl
  simp only [id_eq, integral_id_gaussianReal, mul_zero, add_zero] at h₀
  refine ⟨h₀, ?_⟩
  have hs (s : ℝ≥0) : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 s) = s := by
    simpa only [variance_eq_integral measurable_id.aemeasurable, id_eq, integral_id_gaussianReal,
      sub_zero] using (variance_id_gaussianReal (μ := 0) (v := s))
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable h₀]
  change (∫ x, x ^ 2 ∂reattachmentJumpLaw p q₁ q₂ s₁ s₂) = _
  rw [integrate_jump (f := fun x ↦ x ^ 2) p q₁ q₂ s₁ s₂ (hL s₁).integrable_sq
      (hL s₂).integrable_sq (by norm_num), hs, hs]
  ring

/-- For `p,q₁,q₂` in `[0,1]` and nonnegative `s₁,s₂`, using the marginal return probability
in both branches changes the jump-variance calculation: the true variance minus the product
of separately averaged return probability and jump variance is
`p*(1-p)*(q₁-q₂)*(s₁-s₂)`.

Sources:
- Derived from Klobusicky, Fricks and Kramer, [§4.4, (57)–(61)](https://arxiv.org/abs/2007.02169),
  by comparison with the reattachment term in §5.3, (83). -/
theorem reattachmentJump_variance_sub_product (p q₁ q₂ : unitInterval) (s₁ s₂ : ℝ≥0) :
    Var[id; reattachmentJumpLaw p q₁ q₂ s₁ s₂] -
      ((p : ℝ) * q₁ + (1 - (p : ℝ)) * q₂) * (p * s₁ + (1 - (p : ℝ)) * s₂) =
      p * (1 - (p : ℝ)) * ((q₁ : ℝ) - q₂) * ((s₁ : ℝ) - s₂) := by
  rw [(reattachmentJump_moments ..).2]
  ring

end TwoMotorRenewalTransport
