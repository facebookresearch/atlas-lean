/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles
import Mathlib.Tactic.NormNum

/-!
# Tests for cycles of exact covering system digraphs with slope -2

Concrete loops, cyclic vertices, residue classes, modular orbits, and scaling for
the cycle classification in Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107,
Theorem 10.
-/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles

open MetaMathlibExt

private theorem order_five : orderOf (-2 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by decide)).mpr
  refine ⟨by decide, ?_⟩
  intro m hm hn
  have hc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hc with rfl | rfl | rfl <;> decide

example : ecsdAdj ![-2, -2] ![0, (9 : ℤ)] 0 0 := by
  exact ((ecsd_neg_two_neg_two_cycles 9 (by decide)).1 0).mpr (Or.inl rfl)

example : ecsdAdj ![-2, -2] ![0, (9 : ℤ)] 3 3 := by
  exact ((ecsd_neg_two_neg_two_cycles 9 (by decide)).1 3).mpr (Or.inr (by decide))

example : ¬ ecsdAdj ![-2, -2] ![0, (9 : ℤ)] 1 1 := by
  intro h
  have hh := ((ecsd_neg_two_neg_two_cycles 9 (by decide)).1 1).mp h
  norm_num at hh

example : Relation.TransGen (ecsdAdj ![-2, -2] ![0, (5 : ℤ)]) (-1) (-1) := by
  exact ((ecsd_neg_two_neg_two_cycles 5 (by decide)).2.1 (-1)).mpr (by decide)

example : ¬ Relation.TransGen (ecsdAdj ![-2, -2] ![0, (5 : ℤ)]) 4 4 := by
  intro h
  have hh := ((ecsd_neg_two_neg_two_cycles 5 (by decide)).2.1 4).mp h
  norm_num at hh

example : {m : ℤ | Relation.TransGen (ecsdAdj ![-2, -2] ![0, (5 : ℤ)]) m m}.ncard = 5 := by
  exact ((ecsd_neg_two_neg_two_cycles 5 (by decide)).2.2.1 (by decide)).1

example : ∃! m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![0, (5 : ℤ)]) m m ∧
    m ≡ 27 [ZMOD 5] := by
  exact ((ecsd_neg_two_neg_two_cycles 5 (by decide)).2.2.1 (by decide)).2 27

example : {m : ℤ | Relation.TransGen (ecsdAdj ![-2, -2] ![0, (9 : ℤ)]) m m}.ncard = 10 := by
  exact ((ecsd_neg_two_neg_two_cycles 9 (by decide)).2.2.2.1 (by decide)).1

example : ∃! m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![0, (9 : ℤ)]) m m ∧
    m ≡ 20 [ZMOD 9] := by
  exact ((ecsd_neg_two_neg_two_cycles 9 (by decide)).2.2.2.1 (by decide)).2.1 20 (by decide)

example : IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (9 : ℤ)]) [-3, 6] := by
  exact ((ecsd_neg_two_neg_two_cycles 9 (by decide)).2.2.2.1 (by decide)).2.2

example : IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (5 : ℤ)]) [1, 3, -1, 2] := by
  have h := (ecsd_neg_two_neg_two_cycles 5 (by decide)).2.2.2.2.1
  convert h using 1
  norm_num [order_five, List.range_succ]

example : IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (15 : ℤ)]) [3, 9, -3, 6] := by
  have h := (ecsd_neg_two_neg_two_cycles 15 (by decide)).2.2.2.2.2.1
    3 (by decide) (by decide) (by decide) (by decide)
  change IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (15 : ℤ)])
    ((List.range (orderOf (-2 : ZMod 5))).map
      fun k => (3 * (-2) ^ k + ((15 : ℤ) - 1) / 3) % 15 - ((15 : ℤ) - 1) / 3) at h
  convert h using 1
  norm_num [order_five, List.range_succ]

example : IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (5 : ℤ)]) [1, 3, -1, 2] ↔
    IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (15 : ℤ)]) [3, 9, -3, 6] := by
  simpa using (ecsd_neg_two_neg_two_cycles 15 (by decide)).2.2.2.2.2.2
    5 3 (by decide) [1, 3, -1, 2]

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles
