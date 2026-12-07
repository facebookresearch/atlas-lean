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

For the point mass at `((), true)` on `Unit × Bool`, the constant `1` is a Bayes predictor. With
the predictor `0`, the auditor `1` and `α = 1`, both clauses of
`integral_sq_sub_le_of_correction` apply (the second on the level set `{p = 0}`), and both sides
of each inequality equal `0`.
-/

open MeasureTheory Set

namespace Cslib.MachineLearning.MultiaccuracyCorrection

-- The point mass at `((), true)`.
private noncomputable def pointMass : Measure (Unit × Bool) := Measure.dirac ((), true)

private instance : IsProbabilityMeasure pointMass := by
  unfold pointMass
  infer_instance

-- Under the point mass, the label is `1` almost everywhere.
private lemma label_ae_eq_one :
    (fun z : Unit × Bool => (z.2.toNat : ℝ)) =ᵐ[pointMass] fun _ => 1 := by
  unfold pointMass
  rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
  simp

-- Under the point mass at `((), true)`, the constant `1` is a Bayes predictor.
private theorem isBayesPredictor_one : IsBayesPredictor pointMass (fun _ => 1) := by
  have hm : MeasurableSpace.comap (Prod.fst : Unit × Bool → Unit) inferInstance ≤
      (inferInstance : MeasurableSpace (Unit × Bool)) := measurable_fst.comap_le
  have h := condExp_congr_ae (m := MeasurableSpace.comap Prod.fst inferInstance)
    label_ae_eq_one
  rw [condExp_const hm] at h
  exact h.symm

/-- Under the point mass at `((), true)`, with the Bayes predictor `1`, the predictor `0`, the
auditor `1` and `α = 1`, the first clause applies, and both sides of its inequality equal `0`. -/
example :
    ∫ z, ((projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
        1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) - (fun _ : Unit => (1 : ℝ)) z.1) ^ 2 ∂pointMass ≤
      ∫ z, ((fun _ : Unit => (0 : ℝ)) z.1 - (fun _ : Unit => (1 : ℝ)) z.1) ^ 2 ∂pointMass -
        1 ^ 2 ∧
    ∫ z, ((projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
        1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) - (fun _ : Unit => (1 : ℝ)) z.1) ^ 2 ∂pointMass =
      0 ∧
    ∫ z, ((fun _ : Unit => (0 : ℝ)) z.1 - (fun _ : Unit => (1 : ℝ)) z.1) ^ 2 ∂pointMass -
        1 ^ 2 = 0 := by
  refine ⟨(integral_sq_sub_le_of_correction pointMass isBayesPredictor_one measurable_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) measurable_const (fun _ => ⟨by norm_num, le_rfl⟩)
    zero_le_one).1 ?_, ?_, ?_⟩
  · unfold pointMass
    rw [integral_dirac]
    norm_num
  · unfold pointMass
    rw [integral_dirac, coe_projIcc]
    norm_num
  · unfold pointMass
    rw [integral_dirac]
    norm_num

/-- Under the point mass at `((), true)`, with the Bayes predictor `1`, the predictor `0`, the
auditor `1`, `α = 1` and the level `v = 0`, the second clause applies, and both sides of its
inequality equal `0`. -/
example :
    ∫ z, ((if (fun _ : Unit => (0 : ℝ)) z.1 = 0 then
        (projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
          1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) else (fun _ : Unit => (0 : ℝ)) z.1) -
        (fun _ : Unit => (1 : ℝ)) z.1) ^ 2 ∂pointMass ≤
      ∫ z, ((fun _ : Unit => (0 : ℝ)) z.1 - (fun _ : Unit => (1 : ℝ)) z.1) ^ 2 ∂pointMass -
        1 ^ 2 ∧
    ∫ z, ((if (fun _ : Unit => (0 : ℝ)) z.1 = 0 then
        (projIcc 0 1 zero_le_one ((fun _ : Unit => (0 : ℝ)) z.1 +
          1 * (fun _ : Unit => (1 : ℝ)) z.1) : ℝ) else (fun _ : Unit => (0 : ℝ)) z.1) -
        (fun _ : Unit => (1 : ℝ)) z.1) ^ 2 ∂pointMass = 0 := by
  refine ⟨(integral_sq_sub_le_of_correction pointMass isBayesPredictor_one measurable_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) measurable_const (fun _ => ⟨by norm_num, le_rfl⟩)
    zero_le_one).2 0 ?_, ?_⟩
  · unfold pointMass
    rw [integral_dirac]
    norm_num
  · unfold pointMass
    rw [integral_dirac, ite_eq_left rfl, coe_projIcc]
    norm_num

end Cslib.MachineLearning.MultiaccuracyCorrection
