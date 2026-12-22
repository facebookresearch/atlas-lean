/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ProjectiveBadWordCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Small random binary generator matrices

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161; these finite rank counts and small-dimensional checks are evaluations of the projective refinement here, not examples from the exercise.
-/

open InformationTheory.ProjectiveBadWords Finset
open scoped LinearAlgebra.Projectivization
private abbrev F := ZMod 2
private abbrev V := Fin 2 → F
private abbrev Mat := Matrix (Fin 2) (Fin 2) F
private def nulls (M : Mat) := (univ.filter fun x : V ↦ x ≠ 0 ∧ M.mulVec x = 0).card

-- Binary lines have one nonzero member. Counts of matrices with 0,1,3 bad lines are
-- respectively 6,9,1. Failure is 10/16, exactly Lp−(L−1)p², smaller than Lp=3/4.
private lemma lines (M : Mat) : bad ({0} : Finset V) M = nulls M := by
  have h : Invariant ({0} : Finset V) := by
    intro u y; simp [Units.smul_def, smul_eq_zero, u.ne_zero]
  simpa [nulls, ZMod.card] using ((multiples _ h M).2.symm)
example : (univ.filter fun M : Mat ↦ bad ({0} : Finset V) M = 0).card = 6 ∧
    (univ.filter fun M : Mat ↦ bad ({0} : Finset V) M = 1).card = 9 ∧
    (univ.filter fun M : Mat ↦ bad ({0} : Finset V) M = 3).card = 1 := by simp_rw [lines]; decide
example : Nat.card (ℙ (ZMod 3) (Fin 2 → ZMod 3)) = 4 := by
  rw [trials]; norm_num [ZMod.card]
example : Nat.card (ℙ F (Fin 0 → F)) = 0 := by rw [trials]; simp

-- In one ternary dimension the two distinct nonzero messages vanish together for exactly
-- one of the three matrices, not one ninth of them as independent events would predict.
example : (univ.filter fun M : Matrix (Fin 1) (Fin 1) (ZMod 3) ↦
    M.mulVec (fun _ ↦ 1) = 0 ∧ M.mulVec (fun _ ↦ 2) = 0).card = 1 := by decide
