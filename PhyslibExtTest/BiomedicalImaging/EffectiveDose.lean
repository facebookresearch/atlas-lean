/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.BiomedicalImaging.EffectiveDose
import all MathlibExt.Physics.MeanAbsorbedDose
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.NormNum

/-! # Tests for effective dose -/

open MeasureTheory WantedExt.Physics

-- Two unit-mass tissues. With radiation weight 2, the mean doses are 2 for false and 6 for true.
-- Unequal tissue weights give 2/4 + 3*6/4 = 5, not the unweighted mean 4.
example :
    (effectiveDose (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (fun t : Bool => {t}) (fun t => {t}) measurableSet_singleton measurableSet_singleton
      (fun t => by simp) (fun t => by simp)
      {()} (fun _ => 2) (fun _ => VectorMeasure.dirac false 2)
      (fun _ => VectorMeasure.dirac true 6) (fun t => if t then 3 / 4 else 1 / 4)).val = 5 := by
  norm_num [effectiveDose, equivalentDose, meanAbsorbedDose, Fintype.sum_bool,
    count_real_singleton, VectorMeasure.dirac, Set.indicator]

-- With no radiation contributions, neither model contributes to the sum.
example {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (effectiveDose (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (fun _ : ι => {false}) (fun _ => {true}) (fun _ => measurableSet_singleton _)
      (fun _ => measurableSet_singleton _) (fun _ => by simp)
      (fun _ => by simp) (∅ : Finset Unit) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) w).val = 0 := by
  simp [effectiveDose, equivalentDose]
