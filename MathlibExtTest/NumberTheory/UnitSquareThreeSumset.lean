/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.UnitSquareThreeSumset

open MetaMathlibExt
open scoped Pointwise

-- At the smallest allowed prime, compute the nonzero squares and all three-term sums directly.
example : ((Finset.univ.erase (0 : ZMod 7)).image (· ^ 2)) = {1, 2, 4} := by
  decide

example :
    let S := (Finset.univ.erase (0 : ZMod 7)).image (· ^ 2)
    S + S.image (· * 2) + S.image (· * 3) = Finset.univ := by
  decide

-- The square of 8 reduces to 1 modulo 7 but adjusts the sum from 6 to 20 modulo 49.
example : IsUnit (8 : ZMod 49) ∧ (8 : ZMod 7) = 1 ∧
    (8 : ZMod 49) ^ 2 * 1 + 1 ^ 2 * 2 + 1 ^ 2 * 3 = 20 := by
  exact ⟨(ZMod.isUnit_iff_coprime 8 49).mpr (by decide), by decide, by decide⟩

-- Modulo 1 the unit square 1 represents the only residue even though it is also zero.
example (x : Fin 3 → ZMod 1) (z : ZMod 1) :
    IsUnit (1 : ZMod 1) ∧ (∑ i, (1 : ZMod 1) ^ 2 * x i) = z :=
  ⟨isUnit_one, Subsingleton.elim _ _⟩

example (z : ZMod (7 ^ 2)) :
    ∃ a : Fin 3 → ZMod (7 ^ 2), (∀ i, ∃ u : ZMod (7 ^ 2), IsUnit u ∧ u ^ 2 = a i) ∧
      ∑ i, a i * ![1, 2, 3] i = z := by
  refine unit_square_three_sumset_eq_univ 7 2 (by decide) (by decide) ![1, 2, 3] ?_ z
  intro i
  fin_cases i
  · exact isUnit_one
  · exact (ZMod.isUnit_iff_coprime 2 (7 ^ 2)).mpr (by decide)
  · exact (ZMod.isUnit_iff_coprime 3 (7 ^ 2)).mpr (by decide)
