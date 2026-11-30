/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaGenFun

open MetaMathlibExt Polynomial

-- For i = 1 and j = 2 there is no one-letter word. The only two-letter word is 12.
example : PowerSeries.coeff 1 (PowerSeries.mk (fun n => catalanGrowthAreaDist n 2 1)) = 0 ∧
    PowerSeries.coeff 2 (PowerSeries.mk (fun n => catalanGrowthAreaDist n 2 1)) = X ^ 3 := by
  simp only [PowerSeries.coeff_mk]
  have h₁ : catalanGrowthAreaDist 1 2 1 = 0 := by
    simpa using (catalanGrowthAreaDist_succ 2 2 1 le_rfl (by decide) (by decide)).2
  have h₂ : catalanGrowthAreaDist 1 2 2 = X ^ 2 := by
    simpa using (catalanGrowthAreaDist_succ 2 2 2 le_rfl (by decide) le_rfl).2
  refine ⟨h₁, ?_⟩
  rw [(catalanGrowthAreaDist_succ 2 2 1 le_rfl (by decide) (by decide)).1,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton, h₁, h₂]
  simp [pow_succ, mul_assoc]

-- At the upper boundary i = j, the one-letter word contributes q^3.
example : PowerSeries.coeff 1 (PowerSeries.mk (fun n => catalanGrowthAreaDist n 3 3)) = X ^ 3 := by
  rw [PowerSeries.coeff_mk]
  simpa using (catalanGrowthAreaDist_succ 2 3 3 le_rfl (by decide) le_rfl).2

example : PowerSeries.mk (fun n => catalanGrowthAreaDist n 2 1) =
    PowerSeries.C (X ^ 3) * PowerSeries.X ^ 2 *
      catalanGrowthDen 0 * PowerSeries.invOfUnit (catalanGrowthDen 2) 1 :=
  catalanGrowthAreaDist_genFun 2 1 (by decide) (by decide)
