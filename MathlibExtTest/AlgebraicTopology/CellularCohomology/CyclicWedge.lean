/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularCohomology.CyclicWedge

open CyclicWedgeCover.Cellular HomologicalComplex

noncomputable section

-- The edge traversing from the last vertex to the first has negative integer difference.
example : difference ℤ 4 (fun i => (i.val : ℤ)) 3 = -3 := by rw [difference_apply]; decide

-- A single edge of weight −2 transfers to −2, but pulling that base class back
-- to the three-sheet cover gives circulation −6.
example : let x := edgeClass 0 (difference ℤ 3) (Pi.single 1 (-2))
    baseOne ℤ 0 (homologyMap (transfer ℤ 3 0) 1 x) = -2 ∧
    coverOne ℤ 3 0 (homologyMap (pull ℤ 3 0) 1 (homologyMap (transfer ℤ 3 0) 1 x)) = -6 := by
  intro x
  have h : coverOne ℤ 3 0 x = -2 := by simp [x, coverOne_class, total_apply, Pi.single_apply]
  constructor
  · exact ((transfer_classes ℤ 3 0).2.1 x).trans h
  · rw [(pull_classes ℤ 3 0).2.1, (transfer_classes ℤ 3 0).2.1, h]; decide

-- Non-field coefficients can give both a nonzero kernel and a proper nonzero image.
example : let b := (baseOne (ZMod 6) 1).symm
    homologyMap (pull (ZMod 6) 4 1) 1 (b 3) = 0 ∧
      coverOne (ZMod 6) 4 1 (homologyMap (pull (ZMod 6) 4 1) 1 (b 1)) = 4 := by
  intro b
  constructor
  · rw [pull_one_kernel, LinearEquiv.apply_symm_apply]; decide
  · rw [(pull_classes (ZMod 6) 4 1).2.1, LinearEquiv.apply_symm_apply]; decide

-- With the same four sheets, rational coefficients have no degree-one obstruction.
example : Function.Bijective (homologyMap (pull ℚ 4 1) 1) :=
  (coefficient_contrast 4 1).1 ℚ (by decide)
