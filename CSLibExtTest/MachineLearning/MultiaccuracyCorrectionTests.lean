/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MultiaccuracyCorrection

/-!
# Tests for the multiaccuracy correction

* For every probability measure `D` on `X × Bool`, `integral_sq_sub_le_of_correction` applies
  with the kernel `D.condKernel`.
* For the point mass at `((), true)` on `Unit × Bool`, the constant kernel at the point mass at
  `true` disintegrates it, and its Bayes predictor is `1`. With the predictor `0`, the auditor
  `1` and `α = 1`, both clauses apply (the second on the level set `{p = 0}`). The left side of
  each inequality equals `0`, and so does their common right side.
-/

open MeasureTheory ProbabilityTheory Set
open Cslib.MachineLearning.PACLearning

namespace Cslib.MachineLearning.MultiaccuracyCorrection

/-- For every probability measure `D` on `X × Bool`, the theorem applies with the kernel
`D.condKernel`. -/
example {X : Type*} [MeasurableSpace X] (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {p c : X → ℝ} (hpm : Measurable p) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1) (hcm : Measurable c)
    (hc : ∀ x, c x ∈ Icc (-1 : ℝ) 1) {α : ℝ} (hα : 0 ≤ α)
    (hcorr : α ≤ ∫ z, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D) :
    ∫ z, ((projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) -
        kernelTrueProb D.condKernel z.1) ^ 2 ∂D ≤
      ∫ z, (p z.1 - kernelTrueProb D.condKernel z.1) ^ 2 ∂D - α ^ 2 :=
  (integral_sq_sub_le_of_correction D D.condKernel hpm hp hcm hc hα).1 hcorr

-- The point mass at `((), true)`.
private noncomputable def pointMass : Measure (Unit × Bool) := Measure.dirac ((), true)

private instance : IsProbabilityMeasure pointMass := by
  unfold pointMass
  infer_instance

-- The constant kernel at the point mass at `true`.
private noncomputable def trueKernel : Kernel Unit Bool := Kernel.const Unit (Measure.dirac true)

private instance : IsMarkovKernel trueKernel := by
  unfold trueKernel
  infer_instance

private instance : pointMass.IsCondKernel trueKernel where
  disintegrate := by
    unfold pointMass trueKernel
    rw [Measure.fst, Measure.map_dirac' measurable_fst, Measure.compProd_const,
      Measure.dirac_prod_dirac]

-- The Bayes predictor of the point mass is `1`.
private lemma kernelTrueProb_trueKernel (x : Unit) : (kernelTrueProb trueKernel x : ℝ) = 1 := by
  change (trueKernel x {true}).toReal = 1
  simp [trueKernel]

/-- Under the point mass at `((), true)`, with the constant kernel at the point mass at `true`,
the predictor `0`, the auditor `1` and `α = 1`, the first clause applies, and both sides of its
inequality equal `0`. -/
example :
    ∫ z, ((projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
        1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) - kernelTrueProb trueKernel z.1) ^ 2
          ∂pointMass ≤
      ∫ z, ((fun _ : Unit => (0 : ℝ)) z.1 - kernelTrueProb trueKernel z.1) ^ 2 ∂pointMass -
        1 ^ 2 ∧
    ∫ z, ((projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
        1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) - kernelTrueProb trueKernel z.1) ^ 2
          ∂pointMass = 0 ∧
    ∫ z, ((fun _ : Unit => (0 : ℝ)) z.1 - kernelTrueProb trueKernel z.1) ^ 2 ∂pointMass -
        1 ^ 2 = 0 := by
  refine ⟨(integral_sq_sub_le_of_correction pointMass trueKernel measurable_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) measurable_const (fun _ => ⟨by norm_num, le_rfl⟩)
    zero_le_one).1 ?_, ?_, ?_⟩
  · unfold pointMass
    rw [integral_dirac]
    norm_num
  · unfold pointMass
    rw [integral_dirac, coe_projIcc, kernelTrueProb_trueKernel]
    norm_num
  · unfold pointMass
    rw [integral_dirac, kernelTrueProb_trueKernel]
    norm_num

/-- Under the point mass at `((), true)`, with the constant kernel at the point mass at `true`,
the predictor `0`, the auditor `1`, `α = 1` and the level `v = 0`, the second clause applies,
and the left side of its inequality equals `0`. -/
example :
    ∫ z, ((if (fun _ : Unit => (0 : ℝ)) z.1 = 0 then
        (projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
          1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) else (fun _ : Unit => (0 : ℝ)) z.1) -
        kernelTrueProb trueKernel z.1) ^ 2 ∂pointMass ≤
      ∫ z, ((fun _ : Unit => (0 : ℝ)) z.1 - kernelTrueProb trueKernel z.1) ^ 2 ∂pointMass -
        1 ^ 2 ∧
    ∫ z, ((if (fun _ : Unit => (0 : ℝ)) z.1 = 0 then
        (projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
          1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) else (fun _ : Unit => (0 : ℝ)) z.1) -
        kernelTrueProb trueKernel z.1) ^ 2 ∂pointMass = 0 := by
  refine ⟨(integral_sq_sub_le_of_correction pointMass trueKernel measurable_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) measurable_const (fun _ => ⟨by norm_num, le_rfl⟩)
    zero_le_one).2 0 ?_, ?_⟩
  · unfold pointMass
    rw [integral_dirac]
    norm_num
  · unfold pointMass
    rw [integral_dirac, ite_eq_left rfl, coe_projIcc, kernelTrueProb_trueKernel]
    norm_num

end Cslib.MachineLearning.MultiaccuracyCorrection
