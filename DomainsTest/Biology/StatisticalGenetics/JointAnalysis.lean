/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.JointAnalysis
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Tests for `WantedExt.Biology.JointAnalysisWanted.jointAnalysis_twoStage`

On `ℝ × ℝ` with the product of two standard normal laws, the constant sequences of coordinate
projections are measurable and independent with standard normal laws, so the theorem applies
with `M = 3` markers, `π = 1/2`, thresholds `c₁ = 1`, `c₂ = 2`, stage sizes `100`, `200` and
per-genotype costs `1`, `2`: the pair converges in distribution to `jointNullLaw (1/2)`, the
rejection probability converges to its null value, and the expected cost splits. Concrete
evaluations exercise `passingMarkers` (a passing positive, a failing and a passing negative
marker), `genotypingCost`, `jointStatistic` and both membership branches of
`rejectionRegion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.JointAnalysisWanted
open scoped Topology NNReal Matrix

namespace DomainsTest.Biology.JointAnalysis

/-- The product of two standard normal laws: independent stage statistics. -/
noncomputable abbrev stageLaw : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The coordinate projections are independent stage statistics. -/
theorem indepFun_stageLaw :
    (fun ω : ℝ × ℝ => ω.1) ⟂ᵢ[stageLaw] (fun ω : ℝ × ℝ => ω.2) :=
  indepFun_prod measurable_id measurable_id

/-- Constant stage-one statistics converge to the standard normal law. -/
theorem tendsto_stageLaw_fst :
    TendstoInDistribution (fun _ : ℕ => fun ω : ℝ × ℝ => ω.1)
      atTop id (fun _ => stageLaw) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_identDistrib 0 (fun j => ?_) ?_
  · exact IdentDistrib.refl measurable_fst.aemeasurable
  · refine ⟨measurable_fst.aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]

/-- Constant stage-two statistics converge to the standard normal law. -/
theorem tendsto_stageLaw_snd :
    TendstoInDistribution (fun _ : ℕ => fun ω : ℝ × ℝ => ω.2)
      atTop id (fun _ => stageLaw) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_identDistrib 0 (fun j => ?_) ?_
  · exact IdentDistrib.refl measurable_snd.aemeasurable
  · refine ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]

/-- First-stage statistics of three markers. -/
noncomputable def markerStat : Fin 3 → ℝ × ℝ → ℝ := fun i ω => ω.1 + (i.val : ℝ)

/-- The marker statistics are measurable. -/
theorem measurable_markerStat (i : Fin 3) : Measurable (markerStat i) :=
  measurable_fst.add measurable_const

/-- Joint convergence on the product-of-normals instance. -/
theorem joint_twoStage_converges : TendstoInDistribution
    (fun _ : ℕ => fun ω : ℝ × ℝ => WithLp.toLp 2 ![ω.1, jointStatistic (1/2) ω.1 ω.2])
    atTop id (fun _ => stageLaw) (jointNullLaw (1/2)) :=
  (jointAnalysis_twoStage stageLaw 3 (1/2) 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ω => ω.1) (fun _ ω => ω.2) (fun _ => measurable_fst)
    (fun _ => measurable_snd) (fun _ => indepFun_stageLaw) tendsto_stageLaw_fst
    tendsto_stageLaw_snd markerStat measurable_markerStat 100 200 1 2).1

/-- Rejection-probability convergence on the product-of-normals instance. -/
theorem joint_twoStage_rejection : Tendsto
    (fun _ : ℕ => stageLaw.real
      {ω : ℝ × ℝ | (1:ℝ) < |ω.1| ∧ (2:ℝ) < |jointStatistic (1/2) ω.1 ω.2|})
    atTop (𝓝 ((jointNullLaw (1/2)).real (rejectionRegion 1 2))) :=
  (jointAnalysis_twoStage stageLaw 3 (1/2) 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ω => ω.1) (fun _ ω => ω.2) (fun _ => measurable_fst)
    (fun _ => measurable_snd) (fun _ => indepFun_stageLaw) tendsto_stageLaw_fst
    tendsto_stageLaw_snd markerStat measurable_markerStat 100 200 1 2).2.1

/-- Expected-cost identity on the product-of-normals instance. -/
theorem joint_twoStage_cost :
    (∫ ω, genotypingCost 3 100 200 1 2 1 (fun i => markerStat i ω) ∂stageLaw) =
      (3:ℝ) * 100 * 1 +
        (∫ ω, ((passingMarkers 3 1 (fun i => markerStat i ω)).card : ℝ) ∂stageLaw)
          * 200 * 2 :=
  (jointAnalysis_twoStage stageLaw 3 (1/2) 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ω => ω.1) (fun _ ω => ω.2) (fun _ => measurable_fst)
    (fun _ => measurable_snd) (fun _ => indepFun_stageLaw) tendsto_stageLaw_fst
    tendsto_stageLaw_snd markerStat measurable_markerStat 100 200 1 2).2.2

/-- Selection on a mixed vector: passing positive, failing and passing negative markers. -/
theorem passingMarkers_example :
    passingMarkers 3 1 ![2, 0.5, -3] = {0, 2} := by
  ext i
  fin_cases i
  all_goals simp [passingMarkers, Finset.mem_filter]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A negative first-stage statistic passes the gate through its absolute value. -/
theorem passingMarkers_neg_example :
    passingMarkers 2 1 ![-2, 0.5] = {0} := by
  ext i
  fin_cases i
  all_goals simp [passingMarkers, Finset.mem_filter]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Realized cost on a vector with one passing marker out of two. -/
theorem genotypingCost_example :
    genotypingCost 2 100 200 1 2 1 ![-2, 0.5] = 600 := by
  have h : passingMarkers 2 1 ![-2, 0.5] = {0} := passingMarkers_neg_example
  simp only [genotypingCost]
  rw [h]
  norm_num

/-- The joint statistic with `π = 1/4` on `(2, 0)`. -/
theorem jointStatistic_example : jointStatistic (1/4) 2 0 = 1 := by
  have h : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [jointStatistic]
  rw [h]
  norm_num

/-- The joint statistic with `π = 1/2` on `(1, 0)`. -/
theorem jointStatistic_half_example :
    jointStatistic (1/2) 1 0 = Real.sqrt (1/2) := by
  simp [jointStatistic]

/-- A point above both thresholds is rejected. -/
theorem mem_rejectionRegion_example :
    WithLp.toLp 2 ![2, -3] ∈ rejectionRegion 1 2 := by
  change (1:ℝ) < |![2, -3] 0| ∧ (2:ℝ) < |![2, -3] 1|
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A point below the first-stage threshold is not rejected. -/
theorem not_mem_rejectionRegion_example :
    WithLp.toLp 2 ![0.5, -3] ∉ rejectionRegion 1 2 := by
  change ¬((1:ℝ) < |![0.5, -3] 0| ∧ (2:ℝ) < |![0.5, -3] 1|)
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The null law at `π = 1/2` is a probability measure. -/
theorem isProbability_jointNullLaw : IsProbabilityMeasure (jointNullLaw (1/2)) :=
  inferInstance

end DomainsTest.Biology.JointAnalysis
