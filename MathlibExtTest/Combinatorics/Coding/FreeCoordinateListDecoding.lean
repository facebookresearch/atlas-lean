/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.FreeCoordinateListDecoding
import Mathlib.Tactic

namespace FreeCoordinateTest
open MathlibExt.Combinatorics.Coding.FreeCoordinate Finset
open MathlibExt.Combinatorics.Coding.ListDecoding

private def rep (a : Fin 3) : Fin 4 → Fin 3 := fun _ ↦ a
private def C := (univ : Finset (Fin 3)).image rep

-- A perfect match on the tail leaves all three possibilities for the free symbol within
-- radius one. The old radius-one budget was one, since distinct tails differ in four places.
example : IsListDecodable C 1 1 ∧
    ((extend C).filter fun w ↦ hammingDist (fun _ ↦ (0 : Fin 3)) w ≤ 1).card = 3 ∧
    (extend C).card = 9 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold IsListDecodable
  decide +kernel

-- A mismatch already present in the old tail uses the entire radius-one budget. Only one
-- choice of the new symbol survives, although the universal upper bound remains three.
example : let z : Fin 5 → Fin 3 := ![1, 0, 0, 2, 0]
    ((extend C).filter fun w ↦ hammingDist z w ≤ 1).card = 1 := by decide +kernel

-- The original integer radius one is also the floor at relative radius 1/4, both before
-- and after the length grows from four to five.
example : IsListDecodable (extend C) ⌊(1 / 4 : ℝ) * 5⌋₊ 3 := by
  have h : IsListDecodable C 1 1 := by unfold IsListDecodable; decide +kernel
  have h' := relative_list_bound (ρ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num) h
  norm_num at h' ⊢
  exact h'

end FreeCoordinateTest
