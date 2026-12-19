/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.MooreProductHomology

noncomputable section
open ChainComplex.MooreProduct

-- At (6,15) the primitive mixed chain is (2,5), not the boundary (6,15). Testing a
-- negative multiple also detects reversing the orientation of the positive generator.
example : let z := (2 : ℤ) • cell (6 : ℤ) 15 1 2 3 + (5 : ℤ) • cell (6 : ℤ) 15 2 1 3
    ∃ hz : ((product (6 : ℤ) 15).sc 3).g z = 0,
      let u := (product (6 : ℤ) 15).moduleCatCycleClass 3 z hz
      addOrderOf u = 3 ∧ third 6 15 (by decide) ((-4 : ℤ) • u) = (2 : ZMod 3) := by
  intro z
  let c := torsionVector 6 15 1
  have he : (coordinates (6 : ℤ) 15 3).symm c.val = z := by
    simpa [c, z] using torsion_chain 6 15 1
  have hz := assembled_cycle (6 : ℤ) 15 3 c
  rw [he] at hz
  refine ⟨hz, ?_⟩
  have hv := native_class (6 : ℤ) 15 3 z hz c ((coordinates (6 : ℤ) 15 3).symm_apply_eq.mp he).symm
  dsimp only; erw [hv]
  refine ⟨(torsion_order 6 15 (by decide)).1, ?_⟩
  erw [map_zsmul, show third 6 15 (by decide) (classOf (6 : ℤ) 15 3 c) = 1 by
    simpa [c] using third_class 6 15 (by decide) 1]; decide

-- A boundary certificate uses the *same* multiple in both components, not independent
-- tests on the two entries. Three copies are the boundary of one disk product, two are not.
example : matrix (6 : ℤ) 15 3 ![1] = (torsionVector 6 15 3).val ∧
    ¬ ∃ w, matrix (6 : ℤ) 15 3 w = (torsionVector 6 15 2).val := by
  constructor
  · ext i; fin_cases i <;> norm_num [matrix, torsionVector, show Nat.gcd 6 15 = 3 by decide]
  · exact fun h => (by decide : ¬ (3 : ℤ) ∣ 2) (((torsion_order 6 15 (by decide)).2 2).mp h)

-- A cycle presented by its three bidegree coefficients has its actual edge-product residue.
example : let v : cycleModule (6 : ℤ) 15 2 := crossVector 6 15 (-5)
    second 6 15 (by decide) (by decide) (classOf (6 : ℤ) 15 2 v) = (1 : ZMod 3) := by
  intro v; exact (second_class 6 15 (by decide) (by decide) (-5)).trans (by decide)

-- The two axis residues must not be interchanged: coordinates are (y-edge,x-edge).
example : let v : cycleModule (6 : ℤ) 15 1 := ⟨![17,-1], by simp [outgoing, matrix]⟩
    first 6 15 (classOf (6 : ℤ) 15 1 v) = ((5 : ZMod 6), (2 : ZMod 15)) := by
  intro v; exact (first_class 6 15 v).trans (by decide)

-- With relatively prime attaching degrees the mixed cycle is a boundary; the two
-- nonzero factor homology groups alone do not force a nonzero degree-three class.
example : classOf (4 : ℤ) 9 3 (torsionVector 4 9 1) = 0 := by
  apply (third 4 9 (by decide)).injective
  exact (third_class 4 9 (by decide) 1).trans ((by decide : (1 : ZMod 1) = 0).trans
    (map_zero _).symm)
