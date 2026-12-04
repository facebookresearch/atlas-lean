/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveMonotone
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Checks for the monotonicity of anonymous-reserve revenue

A buyer with value `2` for sure has CDF `0` below `2`, so raising the reserve from `1/2` up to `2`
cannot lose revenue; the atom at the right end `2` is allowed because a reserve equal to the value
sells.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

example : anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) (1 / 2) ≤
    anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2 := by
  refine anonymousReserveRevenue_le_of_revenue_monotone _ (by norm_num) (by norm_num)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => continuousOn_const) (fun _ x _ => hasDerivAt_const x 0)
    (fun _ x _ => by simp) (fun _ x hx => ?_) (fun _ => ?_) (fun _ => ?_)
  · rw [Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (show (2 : ℝ) ∉ Iic x from not_le.2 hx.2)]; simp
  · rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (2 : ℝ) ∉ Iio (1 / 2) by norm_num)]; simp
  · rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (2 : ℝ) ∉ Iio 2 from lt_irrefl 2)]; simp

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveRevenue_le_of_revenue_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveRevenue_le_of_revenue_monotone
