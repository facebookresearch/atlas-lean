/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.FrobeniusOfSqZero
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AdjoinRoot

/-! In `𝔽₂[X]/(X³)`, the square of the root is nonzero, but generates a square-zero ideal.
The quotient class of the root is square-zero without a square-zero lift. -/

namespace FrobeniusOfSqZeroTest

noncomputable section

open Polynomial Ideal.Quotient

private abbrev F := ZMod 2
private abbrev relation : F[X] := X ^ 3
private abbrev A := AdjoinRoot relation
private abbrev t : A := AdjoinRoot.root relation

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : CharP A 2 :=
  charP_of_injective_ringHom
    (AdjoinRoot.of.injective_of_monic_of_degree_pos (Polynomial.monic_X_pow 3) (by
      rw [Polynomial.degree_X_pow]
      decide)) 2

private theorem t_cube : t ^ 3 = 0 := by
  simpa only [map_pow, AdjoinRoot.mk_X] using (AdjoinRoot.mk_self (f := relation))

private theorem t_four : t ^ 4 = 0 := by
  change t ^ (3 + 1) = 0
  rw [pow_succ, t_cube, zero_mul]

private theorem t_sq_ne_zero : t ^ 2 ≠ 0 := by
  have h := AdjoinRoot.mk_ne_zero_of_natDegree_lt (f := relation) (Polynomial.monic_X_pow 3)
    (Polynomial.monic_X_pow (R := F) 2).ne_zero (by
      simp only [relation, Polynomial.natDegree_X_pow]
      decide)
  simpa only [map_pow, AdjoinRoot.mk_X] using h

private abbrev I : Ideal A := Ideal.span {t ^ 2}

private theorem ideal_sq : I ^ 2 = ⊥ := by
  rw [Ideal.span_singleton_pow, ← pow_mul]
  change Ideal.span {t ^ 4} = ⊥
  simp only [t_four, Ideal.span_singleton_zero]

private theorem square_mem : t ^ 2 ∈ I := Ideal.subset_span (Set.mem_singleton _)

private abbrev q : A ⧸ I := mk I t
private abbrev descent : A ⧸ I →+* A := frobeniusOfSqZero 2 ideal_sq

example : q ≠ 0 := by
  intro hq
  exact t_sq_ne_zero (Ideal.pow_eq_zero_of_mem (by simpa only [Ideal.zero_eq_bot] using ideal_sq)
    le_rfl (eq_zero_iff_mem.mp hq))

private theorem q_square : q ^ 2 = 0 := by
  rw [← map_pow]
  exact eq_zero_iff_mem.mpr square_mem

example : letI := charP_of_sq_zero 2 ideal_sq; frobenius (A ⧸ I) 2 q = 0 := q_square

private theorem descent_root : descent q = t ^ 2 := rfl

example : mk I (descent q) = 0 := by
  rw [descent_root]
  exact eq_zero_iff_mem.mpr square_mem

example : letI := charP_of_sq_zero 2 ideal_sq; mk I (descent q) = frobenius (A ⧸ I) 2 q :=
  RingHom.congr_fun (mk_comp_frobeniusOfSqZero 2 ideal_sq) q

example : descent q ≠ 0 := descent_root.trans_ne t_sq_ne_zero

example : ¬ ∃ a : A, mk I a = q ∧ a ^ 2 = 0 := by
  intro h
  have hz : q ∈ RingHom.ker descent := (mem_ker_frobeniusOfSqZero_iff 2 ideal_sq q).2 h
  exact t_sq_ne_zero (descent_root.symm.trans (RingHom.mem_ker.mp hz))

example : (t + t ^ 2 : A) ≠ t := by
  intro h
  exact t_sq_ne_zero (add_left_cancel (h.trans (add_zero t).symm))

private theorem shifted_class : mk I (t + t ^ 2) = q := by
  rw [map_add, eq_zero_iff_mem.mpr square_mem, add_zero]

private theorem shifted_square : (t + t ^ 2) ^ 2 = t ^ 2 := by
  rw [add_pow_expChar, ← pow_mul, t_four, add_zero]

example : descent (mk I (t + t ^ 2)) = (t + t ^ 2) ^ 2 := by
  rw [shifted_class, shifted_square, descent_root]

private def augmentation : A →+* F :=
  AdjoinRoot.lift (RingHom.id F) 0 (by simp [relation])

private theorem augmentation_t : augmentation t = 0 := AdjoinRoot.lift_root _

private theorem augmentation_preserves_ideal : I ≤ (⊥ : Ideal F).comap augmentation := by
  apply Ideal.span_le.mpr
  rintro a (rfl : a = t ^ 2)
  change augmentation (t ^ 2) ∈ (⊥ : Ideal F)
  simp only [map_pow, augmentation_t, zero_pow (by decide : (2 : ℕ) ≠ 0), Ideal.zero_mem]

private theorem bot_sq : (⊥ : Ideal F) ^ 2 = ⊥ := by
  rw [← Ideal.zero_eq_bot, zero_pow two_ne_zero]

private abbrev quotientAugmentation : A ⧸ I →+* F ⧸ (⊥ : Ideal F) :=
  Ideal.quotientMap _ augmentation augmentation_preserves_ideal

example : quotientAugmentation q = 0 := by
  rw [Ideal.quotientMap_mk, augmentation_t, map_zero]

example : augmentation (descent q) = 0 := by
  rw [descent_root, map_pow, augmentation_t, zero_pow (by decide : (2 : ℕ) ≠ 0)]

example : frobeniusOfSqZero 2 bot_sq (quotientAugmentation q) = augmentation (descent q) :=
  (RingHom.congr_fun
    (frobeniusOfSqZero_natural 2 ideal_sq bot_sq augmentation augmentation_preserves_ideal) q).symm

private def diagonal : A →+* A × A := (RingHom.id A).prod (RingHom.id A)

local instance : CharP (A × A) 2 :=
  charP_of_injective_ringHom (f := diagonal) (fun _ _ h ↦ congrArg Prod.fst h) 2

private abbrev J : Ideal (A × A) := Ideal.span {((t ^ 2, t ^ 2) : A × A)}

private theorem diagonalIdeal_sq : J ^ 2 = ⊥ := by
  rw [Ideal.span_singleton_pow]
  have hs : (t ^ 2) ^ 2 = 0 := by rw [← pow_mul]; exact t_four
  have hz : ((t ^ 2, t ^ 2) : A × A) ^ 2 = 0 := by
    change ((t ^ 2) ^ 2, (t ^ 2) ^ 2) = (0, 0)
    rw [hs]
  rw [hz, Ideal.span_singleton_zero]

private theorem diagonal_preserves_ideal : I ≤ J.comap diagonal := by
  apply Ideal.span_le.mpr
  rintro a (rfl : a = t ^ 2)
  exact Ideal.mem_span_singleton_self _

private abbrev quotientDiagonal : A ⧸ I →+* (A × A) ⧸ J :=
  Ideal.quotientMap J diagonal diagonal_preserves_ideal

private theorem diagonal_left : (diagonal.comp descent) q = (t ^ 2, t ^ 2) :=
  congrArg diagonal descent_root

private theorem diagonal_right :
    ((frobeniusOfSqZero 2 diagonalIdeal_sq).comp quotientDiagonal) q = (t ^ 2, t ^ 2) := by
  have hq : quotientDiagonal q = mk J (t, t) := Ideal.quotientMap_mk
  change frobeniusOfSqZero 2 diagonalIdeal_sq (quotientDiagonal q) = _
  rw [hq]
  exact frobeniusOfSqZero_mk 2 diagonalIdeal_sq (t, t)

example : ((diagonal.comp descent) q).1 ≠ 0 ∧ ((diagonal.comp descent) q).2 ≠ 0 := by
  rw [diagonal_left]
  exact ⟨t_sq_ne_zero, t_sq_ne_zero⟩

example : ((frobeniusOfSqZero 2 diagonalIdeal_sq).comp quotientDiagonal) q ≠ 0 := by
  rw [diagonal_right]
  exact fun h ↦ t_sq_ne_zero (congrArg Prod.fst h)

example : (diagonal.comp descent) q =
    ((frobeniusOfSqZero 2 diagonalIdeal_sq).comp quotientDiagonal) q :=
  RingHom.congr_fun
    (frobeniusOfSqZero_natural 2 ideal_sq diagonalIdeal_sq diagonal diagonal_preserves_ideal) q

end

end FrobeniusOfSqZeroTest
