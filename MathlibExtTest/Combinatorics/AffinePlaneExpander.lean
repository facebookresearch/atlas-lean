/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.AffinePlaneExpander
import Mathlib.FieldTheory.Finite.GaloisField

open MathlibExt.Combinatorics.RotationMap
open Finset

-- In odd characteristic the minus sign in the intercept matters. The incoming label is
-- the starting row, not the product of the two horizontal coordinates.
example : (affinePlane (ZMod 3)).rot ((1, 2), 2) = ((2, 0), 1) ∧
    (affinePlane (ZMod 3)).rot ((2, 0), 1) = ((1, 2), 2) := by decide

private def atOrigin (p : ZMod 3 × ZMod 3) : ℝ := if p = (0, 0) then 1 else 0

-- Two steps hit the starting point with probability 1/3, no other point of its row,
-- and each point outside that row with probability 1/9.
example (a b : ZMod 3) :
    (affinePlane (ZMod 3)).normalizedWalk ((affinePlane (ZMod 3)).normalizedWalk atOrigin) (a, b) =
      if a = 0 then (if b = 0 then 1 / 3 else 0) else 1 / 9 := by
  rw [(affinePlane_two_steps_and_expansion _).1]
  simp only [Fintype.expect_eq_sum_div_card, atOrigin, sum_ite_eq', mem_univ,
    ite_true, Fintype.card_prod, ZMod.card]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    norm_num [Prod.mk.injEq, ha, hb]

-- A nonprime field order: this graph has sixteen vertices, degree four, and expansion 1/2.
noncomputable local instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

example : Fintype.card (GaloisField 2 2 × GaloisField 2 2) = 16 ∧
    Fintype.card (GaloisField 2 2) = 4 ∧ (affinePlane (GaloisField 2 2)).walkLambda = 1 / 2 := by
  have hq : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    decide
  rw [Fintype.card_prod, affinePlane_walkLambda_eq, hq]
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [Real.sqrt_div', hs]
