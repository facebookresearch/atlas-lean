/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SignCompatibleInternalCycle

/-!
# Tests for loops scaling and sign-vector invariance

The non-degenerate instance `A = !![1, -1, 0]`, `v = ![1, 1, 1]`: the kernel of `A` is the
plane `x 0 = x 1`, and `x = ![1, 1, 0]` is a loop of `v` whose sign pattern uses both
disjuncts (matching signs at `0` and `1`, a zero sign at `2`). Both cases of
`containsLoop_smul_and_sign_invariance` are exercised: positive scaling by `c = 2` keeps
`x` a loop, and sign-vector invariance transfers `ContainsLoop` between `v` and
`w = ![3, 5, 7]` in both directions.
-/

namespace DomainsTest.Biology.Dynamics.SignCompatibleInternalCycle

open Matrix
open WantedExt.Biology.LooplessFluxWanted (ContainsLoop)
open WantedExt.Biology.SignCompatibleInternalCycleWanted (containsLoop_smul_and_sign_invariance)

/-- The instance stoichiometric matrix: its kernel is the plane `x 0 = x 1`. -/
private def A : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, 0]

/-- The instance internal flux. -/
private def v : Fin 3 → ℝ := ![1, 1, 1]

/-- The instance loop of `v`: matches signs at `0` and `1`, vanishes at `2`. -/
private def x : Fin 3 → ℝ := ![1, 1, 0]

/-- A flux with the same sign vector as `v` but different values. -/
private def w : Fin 3 → ℝ := ![3, 5, 7]

/-- The instance loop is nonzero. -/
private theorem hx0 : x ≠ 0 := by
  simp only [x]
  exact Function.ne_iff.mpr ⟨0, by simp⟩

/-- The instance loop lies in the kernel of `A`. -/
private theorem hAx : A *ᵥ x = 0 := by
  simp only [A, x]
  ext i
  fin_cases i
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The instance loop is sign-compatible with `v`. -/
private theorem hsign :
    ∀ i, Real.sign (x i) = Real.sign (v i) ∨ Real.sign (x i) = 0 := by
  simp only [x, v]
  intro i
  fin_cases i
  · left
    simp
  · left
    simp
  · right
    simp [Matrix.cons_val_two]

/-- The instance loop is also sign-compatible with `w`. -/
private theorem hsign_w :
    ∀ i, Real.sign (x i) = Real.sign (w i) ∨ Real.sign (x i) = 0 := by
  simp only [x, w]
  intro i
  fin_cases i
  · left
    simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 3 by norm_num)]
  · left
    simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 5 by norm_num)]
  · right
    simp [Matrix.cons_val_two]

/-- `v` and `w` share the same sign vector. -/
private theorem hsigns : ∀ i, Real.sign (v i) = Real.sign (w i) := by
  simp only [v, w]
  intro i
  fin_cases i
  · simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 3 by norm_num)]
  · simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 5 by norm_num)]
  · simp [Matrix.cons_val_two]
    rw [Real.sign_of_pos (show (0 : ℝ) < 7 by norm_num)]

/-- Positive scaling by `2` keeps the instance loop a loop of `v`. -/
example : (2 : ℝ) • x ≠ 0 ∧ A *ᵥ ((2 : ℝ) • x) = 0 ∧
    ∀ i, Real.sign (((2 : ℝ) • x) i) = Real.sign (v i) ∨
      Real.sign (((2 : ℝ) • x) i) = 0 :=
  (containsLoop_smul_and_sign_invariance A v).1 2 x (by norm_num) hx0 hAx hsign

/-- The instance flux contains a loop. -/
example : ContainsLoop A v := ⟨x, hx0, hAx, hsign⟩

/-- `ContainsLoop` transfers from `v` to `w` along equal sign vectors. -/
example : ContainsLoop A w :=
  ((containsLoop_smul_and_sign_invariance A v).2 w hsigns).mp ⟨x, hx0, hAx, hsign⟩

/-- `ContainsLoop` transfers back from `w` to `v`. -/
example : ContainsLoop A v :=
  ((containsLoop_smul_and_sign_invariance A v).2 w hsigns).mpr ⟨x, hx0, hAx, hsign_w⟩

end DomainsTest.Biology.Dynamics.SignCompatibleInternalCycle
