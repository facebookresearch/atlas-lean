/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.AsymmetricCommitment
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory.AsymmetricCommitment
open MathlibExt.GameTheory.TwoByTwo MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExtTest.GameTheory.AsymmetricCommitment

private noncomputable def coin (p : ℝ) (h : p ∈ Set.Icc (0 : ℝ) 1) := firstProbEquiv.symm ⟨p, h⟩
private theorem wt (p : ℝ) (h) : (coin p h).weights 0 = p := by simp [coin]

-- A strict row commitment yields a unique follower reply, with the follower strictly above Nash.
example : let x := coin (1 / 42) (by constructor <;> norm_num)
    let y := coin 1 (by constructor <;> norm_num)
    (∀ z, bilinPayoff (matrix false) x z ≤ bilinPayoff (matrix false) x y) ∧
    bilinPayoff (matrix true) x y = 85 / 21 ∧ bilinPayoff (matrix false) x y = 31 / 42 := by
  intro x y
  have h := (follower_iff x y).2.mpr (by norm_num [x, y, wt])
  have v := (perturbations x y (1 / 42) (by norm_num)).1 (by norm_num [x, wt]) h
  exact ⟨h, by norm_num at v; exact v.2.1, by norm_num at v; exact v.2.2⟩

-- A strict column commitment tests the coefficient of the column leader's loss from the limit.
example : let y := coin (5 / 12) (by constructor <;> norm_num)
    let x := coin 1 (by constructor <;> norm_num)
    (∀ z, bilinPayoff (matrix true) z y ≤ bilinPayoff (matrix true) x y) ∧
    bilinPayoff (matrix true) x y = 5 / 2 ∧ bilinPayoff (matrix false) x y = 5 / 3 := by
  intro y x
  have h := (follower_iff x y).1.mpr (by norm_num [x, y, wt])
  have v := (perturbations x y (1 / 12) (by norm_num)).2 (by norm_num [y, wt]) h
  exact ⟨h, by norm_num at v; exact v.2.1, by norm_num at v; exact v.2.2⟩

-- The same non-pure reply is legal at a tie even though it is not the favorable pure reply.
example (y : StdSimplex ℝ (Fin 2)) : let x := coin (1 / 21) (by constructor <;> norm_num)
    ∀ z, bilinPayoff (matrix false) x z ≤ bilinPayoff (matrix false) x y := by
  apply (follower_iff ..).2.mpr; norm_num [wt]

example : IsLUB (guarantees true) (86 / 21) ∧ (86 / 21 : ℝ) ∉ guarantees true ∧
    IsLUB (guarantees false) (10 / 3) ∧ (10 / 3 : ℝ) ∉ guarantees false := by
  rw [pessimistic.1, pessimistic.2]; exact ⟨isLUB_Iio, lt_irrefl _, isLUB_Iio, lt_irrefl _⟩

-- Both probabilities are feasible and yield the two stated simultaneous returns.
example : let x := coin (1 / 21) (by constructor <;> norm_num)
    let y := coin (1 / 3) (by constructor <;> norm_num)
    IsBimatrixNash (matrix true) (matrix false) x y ∧
    bilinPayoff (matrix true) x y = 2 ∧ bilinPayoff (matrix false) x y = 10 / 21 := by
  intro x y; have h := (nash x y).1.mpr (by simp [x, y, wt]); exact ⟨h, (nash x y).2 h⟩

#print axioms MathlibExt.GameTheory.AsymmetricCommitment.nash
#print axioms MathlibExt.GameTheory.AsymmetricCommitment.optimistic
#print axioms MathlibExt.GameTheory.AsymmetricCommitment.pessimistic

end MathlibExtTest.GameTheory.AsymmetricCommitment
