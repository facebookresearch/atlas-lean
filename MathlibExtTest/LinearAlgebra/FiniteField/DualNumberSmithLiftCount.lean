/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.DualNumberSmithLiftCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

open scoped DualNumber

private noncomputable abbrev lifts {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (a b : ℕ) :=
  Nat.card {X : Matrix (Fin m) (Fin n) (DualNumber K) //
    X.map TrivSqZeroExt.fst = A ∧ X.HasDualNumberSmithType a b}

private abbrev K := ZMod 2
private def pivot : Matrix (Fin 2) (Fin 2) K := diagonal fun i => if i = 0 then 1 else 0

private theorem rank_pivot : pivot.rank = 1 := by
  rw [pivot, rank_diagonal]; decide

private theorem count_small (b : ℕ) : lifts pivot 1 b =
    8 * Nat.card {D : Matrix (Fin 1) (Fin 1) K // D.rank = b} := by
  have h := (natCard_dualNumber_smith_lifts pivot 1 b rank_pivot).2
  rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at h
  exact h

private theorem binary_scalar (D : Matrix (Fin 1) (Fin 1) K) : D = 0 ∨ D = 1 :=
  (by decide : ∀ M : Matrix (Fin 1) (Fin 1) K, M = 0 ∨ M = 1) D

-- Eight lifts have Smith diagonal (1,0); eight have diagonal (1,ε).
example : lifts pivot 1 0 = 8 ∧ lifts pivot 1 1 = 8 := by
  have z : Nat.card {D : Matrix (Fin 1) (Fin 1) K // D.rank = 0} = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, by simp⟩, fun D => ?_⟩
    rcases binary_scalar D.val with h | h
    · exact Subtype.ext h
    · have h' := D.prop; simp [h] at h'
  have u : Nat.card {D : Matrix (Fin 1) (Fin 1) K // D.rank = 1} = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨1, by simp⟩, fun D => ?_⟩
    rcases binary_scalar D.val with h | h
    · have h' := D.prop; simp [h] at h'
    · exact Subtype.ext h
  rw [count_small, count_small, z, u]; decide

example : lifts pivot 1 2 = 0 := by
  have : IsEmpty {D : Matrix (Fin 1) (Fin 1) K // D.rank = 2} :=
    ⟨fun D => by have h := D.val.rank_le_width; rw [D.prop] at h; omega⟩
  rw [count_small, Nat.card_of_isEmpty, mul_zero]

-- The unperturbed lift always has zero infinitesimal rank, also for rectangular A.
example {F : Type*} [Field F] [Finite F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    (Matrix.of fun i j => (⟨A i j, 0⟩ : DualNumber F)).HasDualNumberSmithType A.rank 0 := by
  apply ((natCard_dualNumber_smith_lifts A A.rank 0 rfl).1 0).mpr
  simp

-- Direct determinant enumeration, independent of the count: det(A+εB) is either zero or ε.
private def dual (x y : K) : DualNumber K := (x, y)

private def detLift (v : Fin 4 → K) : DualNumber K :=
  dual 1 (v 0) * dual 0 (v 3) - dual 0 (v 1) * dual 0 (v 2)

example : (Finset.univ.filter fun v => (detLift v).fst = 0 ∧ (detLift v).snd = 0).card = 8 := by
  decide
example : (Finset.univ.filter fun v => (detLift v).fst = 0 ∧ (detLift v).snd = 1).card = 8 := by
  decide

end Matrix
