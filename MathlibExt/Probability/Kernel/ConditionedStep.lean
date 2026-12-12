/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Normalizing the action of a kernel on a measure

A killed transition kernel acts linearly on measures but loses mass. Normalizing after each
step gives the same law as normalizing just once after the composite transition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- For a kernel `K` from `α` to `β` and a measure `μ` on `α`, divide `K ∘ₘ μ` by its
mass on the whole space. This is a probability law for finite, strictly positive mass;
Mathlib's conditional measure is zero for zero or infinite mass.

Sources: A. Velleret, arXiv:1912.00921v2, §§2.1–2.2 (conditional laws). -/
noncomputable def conditionedStep (K : Kernel α β) (μ : Measure α) : Measure β :=
  cond (K ∘ₘ μ) univ

/-- The normalized transition is a probability measure whenever the output mass of `K`
from `μ` is nonzero and finite.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1; derived here for kernels. -/
theorem conditionedStep_isProbability (K : Kernel α β) (μ : Measure α)
    (h0 : (K ∘ₘ μ) univ ≠ 0) (hfin : (K ∘ₘ μ) univ ≠ ∞) :
    IsProbabilityMeasure (conditionedStep K μ) :=
  cond_isProbabilityMeasure_of_finite h0 hfin

/-- Multiplying the input measure of a kernel by a nonzero finite nonnegative scalar
leaves its normalized output unchanged, including in the zero-output case.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1; derived here for kernels. -/
theorem conditionedStep_smul (K : Kernel α β) (μ : Measure α) {a : ℝ≥0∞}
    (h0 : a ≠ 0) (hfin : a ≠ ∞) : conditionedStep K (a • μ) = conditionedStep K μ := by
  simp only [conditionedStep, cond, Measure.restrict_univ, Measure.comp_smul,
    smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (.inl h0) (.inl hfin)]
  rw [mul_comm a⁻¹, ENNReal.inv_mul_cancel_right h0 hfin]

/-- If the intermediate mass is finite and nonzero, two successive normalized transitions
by `K` and `L` equal the normalized transition by the composite kernel `L ∘ₖ K`. In
particular this gives the semigroup law whenever the unnormalized kernels compose in time.

Sources: A. Velleret, arXiv:1912.00921v2, §2.2; derived here for kernels. -/
theorem conditionedStep_comp (K : Kernel α β) (L : Kernel β γ) (μ : Measure α)
    (h0 : (K ∘ₘ μ) univ ≠ 0) (hfin : (K ∘ₘ μ) univ ≠ ∞) :
    conditionedStep L (conditionedStep K μ) = conditionedStep (L ∘ₖ K) μ := by
  change conditionedStep L (cond (K ∘ₘ μ) univ) = _
  rw [cond, Measure.restrict_univ, conditionedStep_smul L _ (by simpa using hfin)
    (by simpa using h0)]
  simp only [conditionedStep, Measure.comp_assoc]

/-- For finite nonzero output mass, a measure is unchanged by the normalized transition
if and only if the unnormalized transition multiplies it by that mass.

Sources: A. Velleret, arXiv:1912.00921v2, §§2.1–2.2, eigenmeasure identity. -/
theorem conditionedStep_eq_self_iff (K : Kernel α α) (μ : Measure α)
    (h0 : (K ∘ₘ μ) univ ≠ 0) (hfin : (K ∘ₘ μ) univ ≠ ∞) :
    conditionedStep K μ = μ ↔ K ∘ₘ μ = ((K ∘ₘ μ) univ) • μ := by
  change cond (K ∘ₘ μ) univ = μ ↔ _
  rw [cond, Measure.restrict_univ]
  constructor
  · intro h
    calc
      _ = ((K ∘ₘ μ) univ) • (((K ∘ₘ μ) univ)⁻¹ • (K ∘ₘ μ)) := by
        rw [smul_smul, ENNReal.mul_inv_cancel h0 hfin, one_smul]
      _ = _ := congrArg _ h
  · intro h
    calc
      _ = ((K ∘ₘ μ) univ)⁻¹ • (((K ∘ₘ μ) univ) • μ) := congrArg _ h
      _ = μ := by rw [smul_smul, ENNReal.inv_mul_cancel h0 hfin, one_smul]

end ProbabilityTheory.Kernel
