/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SignedFrameRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph SimpleGraph.SignedFrame

private abbrev triangle := completeGraph (Fin 3)
private def positive : Sym2 (Fin 3) → Bool := fun _ => false
private def negative : Sym2 (Fin 3) → Bool := fun _ => true

-- The same three column labels are dependent for the positive triangle, independent
-- for the all-negative triangle over Q, and dependent again after reduction modulo two.
example : rankCode triangle positive false = 2 ∧ rankCode triangle negative false = 3 ∧
    rankCode triangle negative true = 2 := by decide +kernel
example : (incidence triangle negative ℚ).rank = 3 := by
  rw [← rankCode_spec]; decide +kernel
example : (incidence triangle negative (ZMod 2)).rank = 2 := by
  rw [← rankCode_spec]; decide +kernel
example : (frameMatroid triangle negative).Indep triangle.edgeSet :=
  (checkColumns_spec triangle negative ℚ).mp (by decide +kernel)
example : ¬(frameMatroid triangle positive).Indep triangle.edgeSet := fun h =>
  (by decide +kernel : checkColumns triangle positive false ≠ true)
    ((checkColumns_spec triangle positive ℚ).mpr h)
example : ¬(represented triangle negative (ZMod 2)).Indep triangle.edgeSet := fun h =>
  (by decide +kernel : checkColumns triangle negative true ≠ true)
    ((checkColumns_spec triangle negative (ZMod 2)).mpr h)

-- Toggling just vertex 0 changes two of the three signs but leaves the matroid unchanged.
example : frameMatroid triangle (switch negative (fun v => decide (v = 0))) =
    frameMatroid triangle negative := switch_matroid triangle negative ℚ _

-- A disconnected signed graph: a negative triangle, a positive edge, and an isolate.
-- The isolate and the tree are balanced, but the negative triangle is not.
private def rel (a b : Fin 6) := (a < 3 ∧ b < 3) ∨ (a = 3 ∧ b = 4)
private instance : DecidableRel rel := fun a b => inferInstanceAs
  (Decidable ((a < 3 ∧ b < 3) ∨ (a = 3 ∧ b = 4)))
private abbrev mixed := fromRel rel
private instance : DecidableRel mixed.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (rel x y ∨ rel y x)))
private def signs (e : Sym2 (Fin 6)) := decide (e = s(0, 1))
example : rankCode mixed signs false = 4 ∧ rankCode mixed signs true = 3 ∧
    checkColumns mixed signs false = true := by decide +kernel
example : linkColumn signs ℚ 0 1 1 = 1 ∧ linkColumn signs ℚ 3 4 4 = -1 := by decide +kernel

-- A proper restriction of the triangle on the original three vertices. With one edge
-- selected, the other vertex is an isolate and contributes a balanced component.
private def lone (x y : Fin 3) := x = 0 ∧ y = 1
private abbrev singleEdge := fromRel lone
private instance : DecidableRel singleEdge.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x = 0 ∧ y = 1) ∨ (y = 0 ∧ x = 1))))
example : (frameMatroid triangle negative).eRk singleEdge.edgeSet = 1 := by
  have sub : singleEdge.edgeSet ⊆ triangle.edgeSet := edgeSet_mono le_top
  rw [frameMatroid, frame_rank triangle negative ℚ sub (by decide), fromEdgeSet_edgeSet,
    ← count_spec singleEdge negative, Nat.card_eq_fintype_card]
  decide +kernel

-- Two negative triangles sharing their central vertex: neither triangle is a positive
-- cycle, yet all six columns in the connected five-vertex graph cannot be independent.
private def wings (a b : Fin 5) := (a ≤ 2 ∧ b ≤ 2) ∨ ((a = 0 ∨ 2 < a) ∧ (b = 0 ∨ 2 < b))
private instance : DecidableRel wings := fun a b => inferInstanceAs
  (Decidable ((a ≤ 2 ∧ b ≤ 2) ∨ ((a = 0 ∨ 2 < a) ∧ (b = 0 ∨ 2 < b))))
private abbrev bow := fromRel wings
private instance : DecidableRel bow.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (wings x y ∨ wings y x)))
example : rankCode bow (fun _ => true) false = 5 ∧ checkColumns bow (fun _ => true) false = false :=
  by decide +kernel
