/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConditionalKernelInformation

/-!
# Tests for conditional information from marginal kernels

Use the normal library import to test the empty pair space, an independent joint law,
a change of kernel away from the conditioning support, and the exposed experiment and width
normalization.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory RealInnerProductSpace

namespace MathlibExt.Probability

open SubsphereRegression

example : conditionalMutualInformation (0 : Measure (Unit × (Fin 0 × ℝ))) = 0 := by
  let : IsEmpty (Fin 0 × ℝ) := ⟨fun p ↦ Fin.elim0 p.1⟩
  exact conditionalMutualInformation_of_isEmpty _

/-- A probability law supported only at the first of two possible conditioning values. -/
private noncomputable abbrev baseLaw : Measure (Fin 2) := Measure.dirac 0

/-- One standard normal coordinate, with no dependence on the conditioning value. -/
private noncomputable abbrev gaussian : Kernel (Fin 2) ℝ := Kernel.const _ (stdGaussian ℝ)

example : conditionalMutualInformation (baseLaw ⊗ₘ (gaussian ×ₖ gaussian)) = 0 := by
  let Q := baseLaw ⊗ₘ (gaussian ×ₖ gaussian)
  change conditionalMutualInformation Q = 0
  have hQ : Q = Q.fst ⊗ₘ (gaussian ×ₖ gaussian) := by
    simp only [Q, Measure.fst_compProd]
  calc
    _ = InformationTheory.klDiv Q (Q.fst ⊗ₘ (gaussian ×ₖ gaussian)) := by
      rw [conditionalMutualInformation_eq_klDiv_of_disintegration Q (gaussian ×ₖ gaussian) hQ,
        Kernel.fst_prod, Kernel.snd_prod]
    _ = 0 := by rw [← hQ, InformationTheory.klDiv_self]

/-- The constant kernel returning the specified bit. -/
private noncomputable abbrev constantBit (a : Fin 2) : Kernel (Fin 2) (Fin 2) :=
  Kernel.const _ (Measure.dirac a)

/-- The kernel returning its input bit, so it differs from `constantBit 0` at `1`. -/
private noncomputable abbrev identityBit : Kernel (Fin 2) (Fin 2) :=
  Kernel.deterministic id measurable_id

example :
    baseLaw ⊗ₘ (constantBit 0 ×ₖ constantBit 1) =
      baseLaw ⊗ₘ (identityBit ×ₖ constantBit 1) := by
  apply compProd_prod_congr
  · have hz : ∀ᵐ z ∂baseLaw, z = (0 : Fin 2) := by
      rw [ae_iff]
      simp [baseLaw]
    filter_upwards [hz] with z hz
    simp only [hz, Kernel.const_apply, Kernel.deterministic_apply, id_eq]
  · exact Filter.EventuallyEq.rfl

example {d k : ℕ} (p : (Signal d × Fin 2) × Rows k d) :
    exposedJointMap p =
      ((p.2, fun i ↦ ⟪p.2 i, (p.1.1 : EuclideanSpace ℝ (Fin d))⟫), p.1) := rfl

-- Exposing supplied rows takes the pushforward of the actual joint law, not a product law.
local instance : CompactSpace (Signal 2) := Metric.sphere.compactSpace 0 1

example (J : Measure ((Signal 2 × Fin 2) × Rows 1 2)) [IsFiniteMeasure J] :
    exposedInformation J = conditionalMutualInformation (J.map exposedJointMap) := rfl

-- Fresh rows instead come from a Gaussian product with the entire signal–state law.
example (P : Measure (Signal 2 × Fin 2)) [IsFiniteMeasure P] :
    freshInformation P 1 =
      exposedInformation (P.prod (FixedStream.rowsLaw (EuclideanSpace ℝ (Fin 2)) 1)) := rfl

example (P : Measure (Signal 2 × Fin 2)) [IsFiniteMeasure P] :
    averagedFreshInformation P = (freshInformation P 1).toReal := by
  have h : Finset.Icc (hybridFirst 2) (hybridLast 2) = {1} := by decide
  simp [averagedFreshInformation, h, show hybridCount 2 = 1 by decide]

example : hybridFirst 1 = 1 ∧ hybridLast 1 = 0 ∧ hybridCount 1 = 1 := by decide

example (P : Measure (Signal 1 × Fin 2)) [IsFiniteMeasure P] :
    averagedFreshInformation P = 0 := by
  have h : Finset.Icc (hybridFirst 1) (hybridLast 1) = ∅ := by decide
  simp only [averagedFreshInformation, h, Finset.sum_empty, zero_div]

end MathlibExt.Probability
