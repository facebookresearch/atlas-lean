/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.LineIncidenceMoments
import Mathlib.Algebra.Field.ZMod

namespace Submodule.LineIncidenceTests

open Module MathlibExt

private abbrev K := ZMod 2
private abbrev V := Fin 3 → K
private abbrev SLine := Submodule K V
attribute [local instance] Fintype.ofFinite

-- In the Fano plane, three marked points have 9 incidences with projective lines, and
-- the sum of the squares of the degrees is 15, whether or not the points are collinear.
open scoped Classical in
example (S : Finset SLine) (hS : ∀ L ∈ S, finrank K L = 1) (hm : S.card = 3) :
    (∑ P : {P : SLine // finrank K P = 2}, (S.filter (· ≤ P.val)).card) = 9 ∧
      (∑ P : {P : SLine // finrank K P = 2}, (S.filter (· ≤ P.val)).card ^ 2) = 15 := by
  constructor
  · rw [sum_card_line_incidence (by decide) S hS, hm,
      Nat.card_eq_fintype_card (α := K), ZMod.card]
    decide
  · rw [sum_sq_card_line_incidence (by decide) S hS, hm,
      Nat.card_eq_fintype_card (α := K), ZMod.card]
    decide

-- At k = 1 no plane contains two different marked lines, so the bounds pin H down exactly.
example (S : Finset SLine) (hS : ∀ L ∈ S, finrank K L = 1) (hs : S.Nonempty) :
    Nat.card {P : {P : SLine // finrank K P = 1} // ∃ L ∈ S, L ≤ P.val} = S.card := by
  have h := card_planes_meeting_lines_bounds (k := 1) (by decide) S hS hs
  dsimp only at h
  have ha : gaussBinom (Nat.card K) (3 - 1) (1 - 1) = 1 := gaussBinom_zero_right _ _
  rw [ha, ite_eq_right (by decide : ¬2 ≤ 1)] at h
  simp only [one_pow, mul_one, mul_zero, add_zero] at h
  exact le_antisymm h.2 h.1

end Submodule.LineIncidenceTests
