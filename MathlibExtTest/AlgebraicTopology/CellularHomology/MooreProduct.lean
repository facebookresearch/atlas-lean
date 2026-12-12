/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.MooreProduct
import Mathlib.Data.ZMod.Basic

noncomputable section

open ChainComplex.MooreProduct

-- The test is in the actual tensor complex, not just in a prescribed boundary matrix.
-- Its two mixed cells have opposite boundary signs, also for non-integral coefficient rings.
example : let m : ZMod 7 := 3
    let n : ZMod 7 := 5
    let d := (product m n).d 3 2
    coordinates m n 2 (d (cell m n 1 2 3)) 1 = 2 ∧
      coordinates m n 2 (d (cell m n 2 1 3)) 1 = 3 := by
  intro m n d
  have A := cell_boundary m n 1 2 2 rfl
  have B := cell_boundary m n 2 1 2 rfl
  have c := coordinates_cell m n (i := 1) (j := 1) (k := 2) rfl (by decide) (by decide) 1
  change coordinates m n 2 ((product m n).d 3 2 _) 1 = _ ∧
    coordinates m n 2 ((product m n).d 3 2 _) 1 = _
  rw [A, B]
  simp only [↓reduceDIte, OfNat.one_ne_ofNat, pow_one, neg_one_mul, zero_add, add_zero,
    map_smul, Pi.smul_apply, smul_eq_mul]
  rw [c]; decide

-- The top cell is not a cycle: projecting its boundary to the second mixed cell gives six.
example : coordinates (4 : ℤ) 6 3 ((product (4 : ℤ) 6).d 4 3 (cell 4 6 2 2 4)) 1 = 6 := by
  have h := cell_boundary (4 : ℤ) 6 2 2 3 rfl
  erw [h]
  simp only [↓reduceDIte, even_two, Even.neg_pow, one_pow, one_mul, map_add,
    map_smul, Pi.add_apply, Pi.smul_apply]
  erw [coordinates_cell (4 : ℤ) 6 (i := 1) (j := 2) (k := 3) rfl (by decide) (by decide),
    coordinates_cell (4 : ℤ) 6 (i := 2) (j := 1) (k := 3) rfl (by decide) (by decide)]
  decide
