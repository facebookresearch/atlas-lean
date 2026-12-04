/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLawUpper
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- A zero marginal consumes no revenue, regardless of the generalized inverse at zero.
example : lawValue (Measure.dirac (3 : ℝ)) 0 = 0 := by simp [lawValue]

-- Equality sells: both buyers have exactly the common price.
example : (∫ v, anonymousReceipt 3 v ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ))) = 3 := by
  rw [expectedAnonymousRevenue_eq]
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
