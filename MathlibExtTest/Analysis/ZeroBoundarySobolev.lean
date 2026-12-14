/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.ZeroBoundarySobolev

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.PDE.ZeroBoundarySobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- The closure includes zero for the endpoint p = 1 and for the empty open set.
example : ‖(0 : SobolevZero 2 1 (⊥ : TopologicalSpace.Opens (E 1))
    (by decide) le_rfl (by simp))‖ = 0 := norm_zero

-- The dual action uses the real Lebesgue pairing, also on a zero-dimensional domain.
example (U : TopologicalSpace.Opens (E 0))
    (g : Lp ℝ (ENNReal.conjExponent 2) (volume.restrict (U : Set (E 0))))
    (v : SobolevZero 1 2 U le_rfl (by norm_num) (by simp)) :
    sobolevDualOfLp (p := 2) (U := U) (by norm_num) (by simp) g v =
      ∫ x in (U : Set (E 0)), g x * v.1 x :=
  sobolevDualOfLp_apply (by norm_num) (by simp) g v
