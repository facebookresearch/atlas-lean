/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FoldedRootEquation
import Mathlib.Algebra.Field.ZMod

/-! # Sharpness and degeneracies for the affine folded root equation -/

namespace Cslib.CodingTheory.FoldedReedSolomonTests

open FoldedReedSolomon Polynomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5

private abbrev Sol (k : ℕ) {s : ℕ} (a : F[X]) (A : Fin s → F[X]) :=
  {v : Fin k → F // let f := ∑ i : Fin k, monomial i.val (v i)
    a + ∑ j : Fin s, A j * f.comp (C ((2 : F) ^ j.val) * X) = 0}

private lemma cardF : Nat.card F = 5 := Nat.card_eq_fintype_card.trans (ZMod.card 5)

-- All three polynomials share X². The equation is X²(1 - 2f(X) + f(2X)) = 0; every
-- vector (1,b) works, so the exceptional index 1 supplies exactly one free field element.
private noncomputable def A : Fin 2 → F[X] := ![-2 * X ^ 2, X ^ 2]

private noncomputable def liftSolution (b : F) : Sol 2 (X ^ 2) A := by
  refine ⟨![1, b], ?_⟩
  simp [Fin.sum_univ_two, A, ← C_mul_X_pow_eq_monomial, add_comp, mul_comp]
  rw [show C (2 : F) = (2 : F[X]) from map_ofNat C 2]
  ring

example : Nat.card (Sol 2 (X ^ 2) A) = 5 := by
  apply le_antisymm
  · have h := card_rootEquation_le (k := 2) (2 : F) (by decide) (X ^ 2) A
      (Or.inl (pow_ne_zero _ X_ne_zero))
    simpa only [cardF, Nat.reduceSub, pow_one, Sol] using h
  · apply cardF.ge.trans
    apply Nat.card_le_card_of_injective liftSolution
    intro b b' h
    exact congrArg (fun v : Sol 2 (X ^ 2) A ↦ v.val 1) h

-- With one variable coefficient, f(X)=0 has exactly the zero message even at length three.
example : Nat.card (Sol 3 0 (fun _ : Fin 1 ↦ 1)) = 1 := by
  apply le_antisymm
  · have h := card_rootEquation_le (k := 3) (2 : F) (by decide) 0 (fun _ : Fin 1 ↦ (1 : F[X]))
      (Or.inr ⟨0, one_ne_zero⟩)
    simpa [Sol] using h
  · have : Nonempty (Sol 3 0 (fun _ : Fin 1 ↦ 1)) := ⟨⟨0, by simp⟩⟩
    exact Nat.card_pos

-- A nonzero affine term and no nonzero variable coefficient give no roots, not a free list.
example : Nat.card (Sol 3 1 (fun _ : Fin 1 ↦ 0)) = 0 := by
  have : IsEmpty (Sol 3 1 (fun _ : Fin 1 ↦ 0)) := ⟨fun v ↦ (one_ne_zero : (1 : F[X]) ≠ 0) (by simpa using v.property)⟩
  simp

end Cslib.CodingTheory.FoldedReedSolomonTests
