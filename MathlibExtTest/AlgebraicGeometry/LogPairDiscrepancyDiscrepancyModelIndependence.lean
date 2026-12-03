/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyModelIndependence

/-!
# Tests of discrepancy model independence

Positive and negative discrepancy bounds transfer between models of the same valuation.
Unequal discrepancies force the valuations to differ on a nonzero rational function.

References: Hartshorne, *Algebraic Geometry*, II.6; Kollár--Mori,
*Birational Geometry of Algebraic Varieties*, §2.3.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyModelIndependence

open MathlibExt.AlgebraicGeometry.LogPairs
open WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

example (P : LogPair ℚ 2) (M N : BirationalModel P)
    (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : valuationOnBase M p = valuationOnBase N q)
    (h : (1 / 2 : ℝ) ≤ logDiscrepancy M p) :
    (1 / 2 : ℝ) ≤ logDiscrepancy N q := by
  rw [← discrepancy_model_independence ℚ 2 P M N p q (congrFun same)]
  exact h

example (P : LogPair ℚ 2) (M N : BirationalModel P)
    (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : valuationOnBase M p = valuationOnBase N q)
    (h : logDiscrepancy M p < -1) : logDiscrepancy N q < -1 := by
  rw [← discrepancy_model_independence ℚ 2 P M N p q (congrFun same)]
  exact h

example (P : LogPair ℚ 2) (M N : BirationalModel P)
    (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (different : logDiscrepancy M p ≠ logDiscrepancy N q) :
    ∃ a, valuationOnBase M p a ≠ valuationOnBase N q a := by
  classical
  by_contra h
  apply different
  apply discrepancy_model_independence ℚ 2 P M N p q
  intro a
  by_contra ha
  exact h ⟨a, ha⟩

end MathlibExtTest.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyModelIndependence
