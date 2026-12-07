/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
public import Mathlib.Algebra.BigOperators.Fin

/-! # Dual-number fibers over constant scalar tuples -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

private theorem sum_words_eq_zero_iff {S : Type*} [CommRing S] {k n : ℕ} (c : Fin n → S) :
    (∀ w : Fin (k + 1) → Fin n, ∑ j, c (w j) = 0) ↔
      (∀ i, ((k + 1 : ℕ) : S) * c i = 0) ∧ (∀ i j, c i = c j) := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using h (fun _ ↦ i)
    · have pureWord : c i + k • c i = 0 := by
        have hp := h (fun _ ↦ i)
        rw [Fin.sum_univ_succ] at hp
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hp
      have replaceWord : c j + k • c i = 0 := by
        simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin] using h (Fin.cons j fun _ ↦ i)
      exact add_right_cancel (pureWord.trans replaceWord.symm)
  · rintro ⟨pureWord, diagonal⟩ w
    calc
      ∑ j, c (w j) = ∑ _j : Fin (k + 1), c (w 0) :=
        Finset.sum_congr rfl fun j _ ↦ diagonal (w j) (w 0)
      _ = 0 := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          using pureWord (w 0)

/-- For positive order and at least two labels, the original dual augmentation fiber over a
scalar tuple with coordinate `a` at every label consists exactly of the epsilon families with
`(k+1) a^k bᵢ = 0` and `a^k (bᵢ - bⱼ) = 0` for all labels. Products and natural casts are in
the stage ring, and the read and lift are those of `dualPrescribedFiberEquiv`. -/
def dualPrescribedFiberEquiv_of_constant {R : CommRingObjCat (Type u)} {T : Type u}
    (k n : ℕ) (_hk : 0 < k) (_hn : 2 ≤ n)
    {a : T ⟶ R.X} (y : T ⟶ higherInfinitesimalsTuple R.X k n)
    (hconstant : ∀ i, y ≫ coord R.X k n i = a) :
    {x : T ⟶ higherInfinitesimalsTuple (dualNumberObj R.X) k n //
      x ≫ map k n (CommRingObjCat.Hom.mk (dualNumberObj.fstHom R.X) :
        CommRingObjCat.mk (dualNumberObj R.X) ⟶ R) = y} ≃
    {b : Fin n → (T ⟶ R.X) //
      (∀ i, ((k + 1 : ℕ) : T ⟶ R.X) * a ^ k * b i = 0) ∧
      (∀ i j, a ^ k * (b i - b j) = 0)} := by
  refine (dualPrescribedFiberEquiv k n y).trans (Equiv.refl _ |>.subtypeEquiv fun b ↦ ?_)
  have word (w : Fin (k + 1) → Fin n) :
      (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, y ≫ coord R.X k n (w l)) =
        ∑ j, a ^ k * b (w j) := by
    simp only [hconstant, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, mul_comm (b (_))]
  simp only [word, mul_assoc, mul_sub, sub_eq_zero]
  exact sum_words_eq_zero_iff (fun i ↦ a ^ k * b i)

end CategoryTheory.higherInfinitesimalsTuple
