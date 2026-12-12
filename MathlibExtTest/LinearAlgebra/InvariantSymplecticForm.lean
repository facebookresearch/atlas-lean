/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.InvariantSymplecticForm
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Module LinearMap
open LinearMap (BilinForm)

namespace InvariantFormExamples

private abbrev Plane := ℚ × ℚ
private abbrev Op := End ℚ Plane
private abbrev Preserves (A : Opˣ) := ∃ B : BilinForm ℚ Plane,
  B.IsAlt ∧ B.Nondegenerate ∧ ∀ x y, B ((A : Op) x) ((A : Op) y) = B x y
private abbrev singles : Fin 2 → ℕ := fun _ => 0
private abbrev pair : Fin 1 → ℕ := fun _ => 1

private noncomputable def lineBasis : Basis (Σ i, Fin (singles i + 1)) ℚ Plane :=
  (Basis.finTwoProd ℚ).reindex
    { toFun := fun i => ⟨i, 0⟩, invFun := fun j => j.1, left_inv := fun _ => rfl,
      right_inv := by
        rintro ⟨i, j⟩
        have : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
        subst j; rfl }

private lemma lineBasis_apply (i : Fin 2) : lineBasis ⟨i,0⟩ = Basis.finTwoProd ℚ i := by
  rw [lineBasis, Basis.reindex_apply]; rfl

private def diag (a b : ℚˣ) : Opˣ where
  val := (a.val • (1 : End ℚ ℚ)).prodMap (b.val • (1 : End ℚ ℚ))
  inv := ((↑(a⁻¹) : ℚ) • (1 : End ℚ ℚ)).prodMap ((↑(b⁻¹) : ℚ) • (1 : End ℚ ℚ))
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private lemma diag_iff (a b : ℚˣ) : Preserves (diag a b) ↔
    (∃ e : Plane ≃ₗ[ℚ] Plane, ∀ x, e ((diag a b : Op) x) = (↑(diag a b)⁻¹ : Op) (e x)) ∧
      ∀ u : ℚ, (u = 1 ∨ u = -1) → ∀ r : ℕ, Odd r →
        Even (Nat.card {i : Fin 2 //
          (if i = 0 then a.val else b.val) = u ∧ singles i + 1 = r}) := by
  apply End.exists_invariant_alternatingForm_iff_of_jordanBasis (diag a b) singles _ lineBasis
  · intro i; rw [lineBasis_apply]; fin_cases i
    · change (diag a b : Op) (Basis.finTwoProd ℚ 0) = a.val • Basis.finTwoProd ℚ 0
      rw [Basis.finTwoProd_zero]; simp [diag]
    · change (diag a b : Op) (Basis.finTwoProd ℚ 1) = b.val • Basis.finTwoProd ℚ 1
      rw [Basis.finTwoProd_one]; simp [diag]
  · exact fun _ j => Fin.elim0 j

-- These two odd blocks cannot be paired across the signs, despite even dimension and A = A⁻¹.
example : (diag 1 (-1))⁻¹ = diag 1 (-1) ∧ ¬ Preserves (diag 1 (-1)) := by
  refine ⟨by ext <;> simp [diag], fun h => ?_⟩
  have hp := ((diag_iff 1 (-1)).mp h).2 1 (Or.inl rfl) 1 (by decide)
  rw [Nat.card_eq_fintype_card] at hp
  exact (by decide : ¬ Even (Fintype.card {i : Fin 2 //
    (if i = 0 then (1 : ℚˣ).val else (-1 : ℚˣ).val) = 1 ∧ singles i + 1 = 1})) hp

-- Two size-one blocks at the same sign are allowed.
example : Preserves (diag (-1) (-1)) := by
  apply (diag_iff (-1) (-1)).mpr
  refine ⟨⟨LinearEquiv.refl ℚ _, fun x => ?_⟩, ?_⟩
  · simp [diag]
  · intro u _ r _
    rw [Nat.card_eq_fintype_card]
    by_cases h : (-1 : ℚ) = u ∧ 1 = r
    · obtain ⟨rfl, rfl⟩ := h; decide
    · simp [singles, h]

-- Away from the signs, two reciprocal eigenlines pair with each other.
private def two : ℚˣ := Units.mk0 2 (by norm_num)

example : Preserves (diag two two⁻¹) := by
  apply (diag_iff two two⁻¹).mpr
  refine ⟨⟨LinearEquiv.prodComm ℚ ℚ ℚ, fun x => ?_⟩, ?_⟩
  · apply Prod.ext <;> simp [diag]
  · intro u hu r _
    have hn (i : Fin 2) : (if i = 0 then two.val else (two⁻¹).val) ≠ u := by
      rcases hu with rfl | rfl <;> split <;> norm_num [two]
    let _ : IsEmpty {i : Fin 2 //
        (if i = 0 then two.val else (two⁻¹).val) = u ∧ singles i + 1 = r} :=
      ⟨fun i => hn i.val i.property.1⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact ⟨0, rfl⟩

-- A single even-sized block at −1 needs no partner. The inverse has the opposite superdiagonal.
private def shear : Opˣ where
  val := -(1 : Op) + inl ℚ ℚ ℚ ∘ₗ snd ℚ ℚ ℚ
  inv := -(1 : Op) - inl ℚ ℚ ℚ ∘ₗ snd ℚ ℚ ℚ
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private noncomputable def chainBasis : Basis (Σ i, Fin (pair i + 1)) ℚ Plane :=
  (Basis.finTwoProd ℚ).reindex
    { toFun := fun j => ⟨0, j⟩, invFun := fun j => j.2, left_inv := fun _ => rfl,
      right_inv := by rintro ⟨i,j⟩; have : i = 0 := Subsingleton.elim _ _; subst i; rfl }

private lemma chainBasis_apply (i : Fin 1) (j : Fin 2) :
    chainBasis ⟨i,j⟩ = Basis.finTwoProd ℚ j := by rw [chainBasis, Basis.reindex_apply]; rfl

example : Preserves shear := by
  apply (End.exists_invariant_alternatingForm_iff_of_jordanBasis shear pair (fun _ => -1)
    chainBasis ?_ ?_).mpr
  · refine ⟨⟨(LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.neg ℚ), fun x => ?_⟩, ?_⟩
    · apply Prod.ext <;> simp [shear]
    · intro u _ r hr
      have h : 2 ≠ r := by rintro rfl; exact (by decide : ¬ Odd 2) hr
      rw [Nat.card_eq_fintype_card]; simp [pair, h]
  · intro i; rw [chainBasis_apply, Basis.finTwoProd_zero]; simp [shear]
  · intro i j; have : j = 0 := Subsingleton.elim _ _; subst j
    rw [chainBasis_apply, chainBasis_apply]
    change (shear : Op) (Basis.finTwoProd ℚ 1) =
      (-1 : ℚ) • Basis.finTwoProd ℚ 1 + Basis.finTwoProd ℚ 0
    rw [Basis.finTwoProd_one, Basis.finTwoProd_zero]; simp [shear]

end InvariantFormExamples
