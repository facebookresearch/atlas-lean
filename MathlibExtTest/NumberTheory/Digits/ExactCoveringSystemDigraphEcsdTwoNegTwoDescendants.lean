/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoNegTwoDescendants
import Mathlib.Tactic.NormNum

/-!
# Tests for descendants in `G(2n, -2n + a)`

Concrete walks of length three exercise both extreme coefficients, both interior signs,
an excluded endpoint, and an even offset.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Proposition 1.
-/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoNegTwoDescendants

open MetaMathlibExt

example : IsKDescendant (ecsdAdj ![2, -2] ![0, 3]) 3 2 16 := by
  apply (ecsd_two_neg_two_descendants 3 2 16 3 (by decide)).mpr
  exact Or.inl (by norm_num)

example : IsKDescendant (ecsdAdj ![2, -2] ![0, 3]) 3 2 10 := by
  apply (ecsd_two_neg_two_descendants 3 2 10 3 (by decide)).mpr
  exact Or.inr (Or.inl ⟨2, by decide, by decide, Or.inl (by norm_num)⟩)

example : IsKDescendant (ecsdAdj ![2, -2] ![0, 3]) 3 2 (-10) := by
  apply (ecsd_two_neg_two_descendants 3 2 (-10) 3 (by decide)).mpr
  exact Or.inr (Or.inl ⟨2, by decide, by decide, Or.inr (by norm_num)⟩)

example : IsKDescendant (ecsdAdj ![2, -2] ![0, 3]) 3 2 (-4) := by
  apply (ecsd_two_neg_two_descendants 3 2 (-4) 3 (by decide)).mpr
  exact Or.inr (Or.inr (by norm_num))

example : ¬ IsKDescendant (ecsdAdj ![2, -2] ![0, 3]) 3 2 (-16) := by
  intro h
  obtain h | ⟨b, hb, hb', h | h⟩ | h :=
    (ecsd_two_neg_two_descendants 3 2 (-16) 3 (by decide)).mp h
  · norm_num at h
  · norm_num at hb' h
    omega
  · norm_num at h
    omega
  · norm_num at h

example : IsKDescendant (ecsdAdj ![2, -2] ![0, 2]) 3 3 (-20) := by
  apply (ecsd_two_neg_two_descendants 2 3 (-20) 3 (by decide)).mpr
  exact Or.inr (Or.inl ⟨2, by decide, by decide, Or.inr (by norm_num)⟩)

-- Offset 9 has both loops; at offset 5 the only loop among 0 and 1 is at 0.
example :
    ecsdAdj ![2, -2] ![0, 9] 0 0 ∧ ecsdAdj ![2, -2] ![0, 9] 3 3 ∧
      ecsdAdj ![2, -2] ![0, 5] 0 0 ∧ ¬ ecsdAdj ![2, -2] ![0, 5] 1 1 := by
  norm_num [ecsdAdj_two]

-- At offset 5 the positive-length walk 1 → 2 → 1 witnesses cyclicity.
example : Relation.TransGen (ecsdAdj ![2, -2] ![0, 5]) 1 1 ∧ 0 ≤ (1 : ℤ) ∧ 2 * (1 : ℤ) < 5 := by
  refine ⟨(Relation.TransGen.single (b := 2) ?_).tail ?_, by decide, by decide⟩ <;>
    norm_num [ecsdAdj_two]

-- The only predecessor of 3 at offset 5 is 1, but the region x < 0 or 3 ≤ x is forward closed.
example : ¬ Relation.TransGen (ecsdAdj ![2, -2] ![0, 5]) 3 3 := by
  have hout {x : ℤ} (h : Relation.ReflTransGen (ecsdAdj ![2, -2] ![0, 5]) 3 x) :
      x < 0 ∨ 3 ≤ x := by
    induction h with
    | refl => exact Or.inr le_rfl
    | tail _ hedge ih =>
      rw [ecsdAdj_two] at hedge
      omega
  intro h
  obtain ⟨x, hwalk, hlast⟩ := Relation.TransGen.tail'_iff.mp h
  have hx := hout hwalk
  rw [ecsdAdj_two] at hlast
  omega

-- Test transport by computing the edges before and after scaling, for both a cycle and a noncycle.
example :
    IsDigraphCycle (ecsdAdj ![2, -2] ![0, 5]) [1, 2] ∧
      IsDigraphCycle (ecsdAdj ![2, -2] ![0, 15]) ([1, 2].map ((3 : ℤ) * ·)) ∧
      ¬ IsDigraphCycle (ecsdAdj ![2, -2] ![0, 5]) [1, 3] ∧
      ¬ IsDigraphCycle (ecsdAdj ![2, -2] ![0, 15]) ([1, 3].map ((3 : ℤ) * ·)) := by
  norm_num [isDigraphCycle_pair, ecsdAdj_two]

example : Relation.TransGen (ecsdAdj ![2, -2] ![0, 5]) 2 2 := by
  exact ((ecsd_two_neg_two_cycles 5 (by decide)).2.1 2).2 (by decide)

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoNegTwoDescendants
