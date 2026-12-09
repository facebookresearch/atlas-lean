/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdOneComponentIff
import Mathlib.Tactic.NormNum

/-!
# Tests for connectivity of exact covering system digraphs with slope −2

The positive and negative branches give connected graphs at `a = 10` and `a = -8`.
The graph at `a = 6` is disconnected.

Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 15.
-/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdOneComponentIff

open MetaMathlibExt

example (x y : ℤ) : Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 10]) x y := by
  apply (ecsd_one_component_iff 10 (by decide)).mpr ?_ x y
  exact ⟨2, Or.inl (by norm_num)⟩

example (x y : ℤ) : Relation.EqvGen (ecsdAdj ![-2, -2] ![1, -8]) x y := by
  apply (ecsd_one_component_iff (-8) (by decide)).mpr ?_ x y
  exact ⟨2, Or.inr (by norm_num)⟩

example : ¬ ∀ x y : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 6]) x y := by
  intro h
  obtain ⟨m, h | h⟩ := (ecsd_one_component_iff 6 (by decide)).mp h <;>
    cases m <;> norm_num [pow_succ] at h <;> omega

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdOneComponentIff
