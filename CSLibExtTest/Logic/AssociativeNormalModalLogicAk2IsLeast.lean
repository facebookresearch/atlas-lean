/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.AssociativeNormalModalLogicAk2IsLeast
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests for the least associative normal modal logic

Exercise normality on a multiplication frame with three distinct positive factors, and
use minimality to derive one direction of associativity in every associative normal logic.
The atom counterexample ensures that the semantic logic is a proper set of formulas.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 and the remark after Definition 2.6 that
`AK₂ = Log(A)`, numbered as in
https://arxiv.org/abs/2506.16366v2.
-/

namespace CSLibExtTest.Logic.AssociativeNormalModalLogicAk2IsLeast

open AssociativeModalLogic AssociativeModalLogic.Wanted
open Cslib.Logic.Modal (Model Satisfies Proposition)

private def multiplicationModel : Model ℕ signature ℕ where
  toFrame := Frame.ofSemigroup ℕ
  v x n := x = if n = 0 then 5 else if n = 1 then 7 else 11

example : Satisfies multiplicationModel 385
    (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2))) := by
  have h := ak2_isLeast.1.2 ℕ (Frame.ofSemigroup ℕ)
    (Frame.ofSemigroup_isAssociative ℕ) multiplicationModel rfl 385
  apply (Satisfies.iff_iff_iff.mp h).mp
  change Satisfies multiplicationModel 385
    (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
  rw [satisfies_binaryDiamond]
  refine ⟨35, 11, ?_, by simp [multiplicationModel, Satisfies], rfl⟩
  change Satisfies multiplicationModel 35 (binaryDiamond (.atom 0) (.atom 1))
  rw [satisfies_binaryDiamond]
  exact ⟨5, 7, by simp [multiplicationModel, Satisfies],
    by simp [multiplicationModel, Satisfies], rfl⟩

example : Satisfies multiplicationModel 35
    (Proposition.iff (binaryDiamond (.or (.atom 0) (.atom 2)) (.atom 1))
      (.or (binaryDiamond (.atom 0) (.atom 1)) (binaryDiamond (.atom 2) (.atom 1)))) :=
  ak2_isLeast.1.1.2.1 (.atom 0) (.atom 2) (.atom 1) ℕ (Frame.ofSemigroup ℕ)
    (Frame.ofSemigroup_isAssociative ℕ) multiplicationModel rfl 35

example : ¬ AK2.{0, 0} (.atom 0) := by
  intro h
  have hs := h ℕ (Frame.ofSemigroup ℕ) (Frame.ofSemigroup_isAssociative ℕ)
    multiplicationModel rfl 7
  change 7 = 5 at hs
  contradiction

example (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    Proposition.imp (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
      (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2))) ∈ L := by
  apply ak2_isLeast.2 hL
  intro X F hF M hM x
  apply Satisfies.imp_iff_imp.mpr
  exact (Satisfies.iff_iff_iff.mp (ak2_isLeast.1.2 X F hF M hM x)).mp

end CSLibExtTest.Logic.AssociativeNormalModalLogicAk2IsLeast
