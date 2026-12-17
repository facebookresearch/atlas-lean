/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.AdditiveFoldedMultiplier
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.CodingTheory.AdditiveFoldedMultiplier Polynomial Matrix Finset
open scoped Matrix
open Cslib.CodingTheory

namespace CSLibExtTest.Coding.AdditiveFoldedMultiplier

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5

-- The mix between first and second differences is 2X+1, not a constant and not zero.
example : multiplier F 3 2 1 = 2 * X + 1 := by
  change AdditiveFoldedMultiplier.row F 2 1 = _
  have hx : forward F X = X := by
    change (X : F[X]) * (taylor (1 : F) X - X) = X
    rw [taylor_X, C_1]; ring
  have ho : forward F 1 = 0 := by
    change X * (taylor (1 : F) 1 - 1) = _
    rw [taylor_one, C_1, sub_self, mul_zero]
  simp only [AdditiveFoldedMultiplier.row, ite_true, one_ne_zero, ite_false, hx, ho, map_zero,
    zero_add, add_zero, taylor_X, C_1, map_add]
  ring

-- Polynomial evaluation here is matrix squaring, not entrywise squaring. At x=1 the
-- lower-left entry of T is 1, but the same entry of T² is 3 in the field of size five.
example : atPoint 2 (1 : F) (X ^ 2) 1 0 = 3 := by
  rw [map_pow, sq, Matrix.mul_apply, Fin.sum_univ_two]
  simp [atPoint, multiplier, AdditiveFoldedMultiplier.row, forward, smul_eq_mul]
  decide

private lemma point_C (a : F) (u : Fin 2 → F) : atPoint 2 1 (C a) *ᵥ u = a • u := by
  rw [atPoint, AlgHom.comp_apply, aeval_C, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    smul_mulVec, one_mulVec]

/-- **Overlapping windows that require a nonconstant multiplier.** Over the field with
five elements take one block at $x=1$ with data $(1,0,1)$, with two overlapping length-two
windows. The polynomial pair $(X-1,-1)$ annihilates their sum after applying the respective
matrix multipliers. No nonzero pair of constant polynomials does so.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, first (e), Eq. (17.21), p. 369; the problem evaluates A_j(T) at
prime-field block points in its window equations; the F₅ block (1,0,1) at 1 is a test chosen
here where (X−1,−1) works but no nonzero constant pair does. -/
public theorem overlapping_windows :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let u := (![1, 0] : Fin 2 → ZMod 5)
    let v := (![0, 1] : Fin 2 → ZMod 5)
    atPoint 2 1 (X - 1) *ᵥ u + atPoint 2 1 (-1) *ᵥ v = 0 ∧
      ∀ a b : ZMod 5, atPoint 2 1 (C a) *ᵥ u + atPoint 2 1 (C b) *ᵥ v = 0 → a = 0 ∧ b = 0 := by
  intro _ u v
  constructor
  · rw [map_sub, map_one, map_neg, map_one, sub_mulVec, neg_mulVec, one_mulVec, one_mulVec]
    have hM : atPoint 2 (1 : F) X = !![1,0;1,2] := by
      rw [atPoint, AlgHom.comp_apply, aeval_X, AlgHom.mapMatrix_apply]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [multiplier, AdditiveFoldedMultiplier.row, forward, smul_eq_mul, one_add_one_eq_two]
    rw [hM]
    dsimp only [u, v]; decide +kernel
  · intro a b h
    rw [point_C, point_C] at h
    exact ⟨by simpa [u, v] using congrFun h 0, by simpa [u, v] using congrFun h 1⟩

end CSLibExtTest.Coding.AdditiveFoldedMultiplier
