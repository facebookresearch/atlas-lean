/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Classification.FiniteGroupFairness
import Mathlib.Tactic.NormNum

open Cslib.MachineLearning.FiniteGroupFairness
open MathlibExt.Probability.FiniteConditioning
open scoped Classical

namespace Cslib.MachineLearning.FiniteGroupFairness.Tests

private noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def binaryScore (b : Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨if b then 1 else 0, by cases b <;> simp⟩

private noncomputable def uniform : JointLaw (Bool × Bool × Bool) Bool where
  weight := fun _ => 1 / 8
  weight_nonneg := fun _ => by norm_num
  sum_weight := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]
  group := Prod.fst
  label := fun ω => ω.2.1
  group_pos a := by cases a <;>
    norm_num [cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type, Fintype.sum_bool]

-- In the two tests below, the sum is evaluated by enumerating each Boolean coordinate.
example : uniform.CalibrationWithinGroups (fun _ => half) := by
  intro ω _
  rcases ω with ⟨a, y, b⟩
  cases a <;>
    norm_num [uniform, half, cellMean, cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type,
      Fintype.sum_bool]

example : ¬ uniform.CalibrationWithinGroups (fun _ => binaryScore true) := by
  intro h
  have h' := h (false, false, false) (by norm_num [uniform])
  norm_num [uniform, binaryScore, cellMean, cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type,
    Fintype.sum_bool] at h'

private noncomputable def mixedScore (ω : Bool × Bool × Bool) : Set.Icc (0 : ℝ) 1 :=
  if ω.1 then half else binaryScore ω.2.2

private theorem uniform_classMass (a y : Bool) : uniform.classMass a y = 1 / 4 := by
  cases a <;> cases y <;>
    norm_num [JointLaw.classMass, uniform, cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type,
      Fintype.sum_bool]

private theorem mixedScore_mean (a y : Bool) :
    cellMean uniform.weight (fun ω => (uniform.group ω, uniform.label ω))
      (fun ω => (mixedScore ω : ℝ)) (a, y) = 1 / 2 := by
  cases a <;> cases y <;>
    norm_num [uniform, mixedScore, half, binaryScore, cellMean, cellMass, Finset.sum_filter, -Finset.sum_const,
      Fintype.sum_prod_type, Fintype.sum_bool]

-- Both conditional score means agree, but one group uses endpoints and the other only 1/2.
example (y : Bool) : uniform.ClassBalance mixedScore y := by
  refine ⟨fun a => ?_, fun a a' => ?_⟩
  · rw [uniform_classMass]; norm_num
  · rw [mixedScore_mean, mixedScore_mean]

example : ¬ uniform.EqualizedOdds mixedScore := by
  intro h
  have hpos (a : Bool) : 0 < uniform.classMass a true := by rw [uniform_classMass]; norm_num
  have h' := h true false true (hpos false) (hpos true) half
  have h0 : binaryScore false ≠ half := by
    intro he
    have := congrArg Subtype.val he
    norm_num [binaryScore, half] at this
  have h1 : binaryScore true ≠ half := by
    intro he
    have := congrArg Subtype.val he
    norm_num [binaryScore, half] at this
  norm_num [JointLaw.classOutputProbability, uniform, mixedScore, cellMean, cellMass,
    Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type, Fintype.sum_bool, h0, h1] at h'

private noncomputable def correlated : JointLaw (Bool × Bool) Bool where
  weight ω := if ω.1 = ω.2 then 3 / 8 else 1 / 8
  weight_nonneg ω := by split <;> norm_num
  sum_weight := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]
  group := Prod.fst
  label := Prod.snd
  group_pos a := by cases a <;>
    norm_num [cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type, Fintype.sum_bool]

-- Perfect prediction satisfies equalized odds even when the base rates differ.
example : correlated.EqualizedOdds Prod.snd := by
  apply (correlated.equalizedOdds_iff_binary_rates Prod.snd).2
  intro y a a' _ _
  cases a <;> cases a' <;> cases y <;>
    norm_num [JointLaw.classOutputProbability, correlated, cellMean, cellMass, Finset.sum_filter, -Finset.sum_const,
      Fintype.sum_prod_type, Fintype.sum_bool]

example : ¬ correlated.StatisticalParity Prod.snd := by
  intro h
  have h' := h true true
  norm_num [correlated, cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type, Fintype.sum_bool] at h'

private noncomputable def missingCell : JointLaw (Bool × Bool) Bool where
  weight ω := if ω.1 && ω.2 then 0 else 1 / 3
  weight_nonneg ω := by split <;> norm_num
  sum_weight := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]
  group := Prod.fst
  label := Prod.snd
  group_pos a := by cases a <;>
    norm_num [cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type, Fintype.sum_bool]

-- The positive class occurs in group false but not in group true. The null atom
-- has score 1, although the conditional mean at its null cell defaults to 0.
example : missingCell.CalibrationWithinGroups (fun ω => binaryScore ω.2) := by
  rintro ⟨a, y⟩ hy
  cases y <;> cases a <;>
    norm_num [missingCell, binaryScore, cellMean, cellMass, Finset.sum_filter,
      -Finset.sum_const, Fintype.sum_prod_type, Fintype.sum_bool] at *

example : missingCell.EqualizedOdds Prod.snd := by
  apply (missingCell.equalizedOdds_iff_binary_rates Prod.snd).2
  intro y a a' ha ha'
  cases a <;> cases a' <;> cases y <;>
    norm_num [JointLaw.classMass, JointLaw.classOutputProbability, missingCell, cellMean,
      cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type, Fintype.sum_bool] at *

-- Positive-class balance cannot be asserted outside its positive-cell domain.
example : ¬ missingCell.ClassBalance (fun ω => binaryScore ω.2) true := by
  intro h
  have h' := h.1 true
  norm_num [JointLaw.classMass, missingCell, cellMass, Finset.sum_filter, -Finset.sum_const, Fintype.sum_prod_type,
    Fintype.sum_bool] at h'

end Cslib.MachineLearning.FiniteGroupFairness.Tests
