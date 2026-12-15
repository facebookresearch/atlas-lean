/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockInversionKernel
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockCubeMoves
public import MathlibExt.LinearAlgebra.Matrix.PairFlipDet
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockMetricTransport
import Mathlib.Tactic.FinCases

/-! # Perturbation of the inversion matrix by a cube vertex

Writing the letters of a row of length `2 * L` in `L` pairs, exchanging the members of the pairs
selected by `σ` changes the inversion matrix of a row `π` by the permutation action of the
exchange and by adding the flip of the selected pairs.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt
open scoped Matrix

variable {L : ℕ}

/-- The inversion matrix of a row, read in the coordinates of the pairs. -/
def pairInv (π : Perm (Fin (L * 2))) : Matrix (Fin L × Fin 2) (Fin L × Fin 2) (ZMod 2) :=
  Matrix.of fun x y => inversionMatrix π (pairEquiv L x) (pairEquiv L y)

lemma inversionMatrix_symm {n : ℕ} (g : Perm (Fin n)) (i j : Fin n) :
    inversionMatrix g i j = inversionMatrix g j i := by
  have hne : i.val = j.val ↔ (g⁻¹ i).val = (g⁻¹ j).val := by
    rw [Fin.val_inj, Fin.val_inj]
    exact ⟨fun e => by rw [e], fun e => g⁻¹.injective e⟩
  simp only [inversionMatrix, Matrix.of_apply, Fin.lt_def]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma inversionMatrix_diag {n : ℕ} (g : Perm (Fin n)) (i : Fin n) : inversionMatrix g i i = 0 := by
  simp [inversionMatrix]

lemma pairInv_transpose (π : Perm (Fin (L * 2))) : (pairInv π)ᵀ = pairInv π := by
  ext x y
  exact inversionMatrix_symm π _ _

lemma pairInv_diag (π : Perm (Fin (L * 2))) (x : Fin L × Fin 2) : pairInv π x x = 0 :=
  inversionMatrix_diag π _

lemma cube_pairEquiv (σ : Fin L → Bool) (x : Fin L × Fin 2) :
    cube σ (pairEquiv L x) = pairEquiv L (flipPerm σ x) := by
  obtain ⟨a, u⟩ := x
  rw [cube_apply]
  simp only [flipPerm, Equiv.prodCongrRight_apply]
  split_ifs <;> rfl

lemma cube_mul_cube (σ : Fin L → Bool) : cube σ * cube σ = 1 := by
  apply Equiv.ext
  intro i
  obtain ⟨⟨a, u⟩, rfl⟩ := (pairEquiv L).surjective i
  rw [Perm.mul_apply, cube_apply, cube_apply]
  cases hs : σ a <;> fin_cases u <;> simp

lemma cube_inv (σ : Fin L → Bool) : (cube σ)⁻¹ = cube σ :=
  inv_eq_of_mul_eq_one_right (cube_mul_cube σ)

private lemma xor_ite_add (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    (if (P ↔ R) then (0 : ZMod 2) else 1) =
      (if (Q ↔ R) then 0 else 1) + (if (P ↔ Q) then 0 else 1) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
    simp only [hP, hQ, hR, iff_true, iff_false, not_true_eq_false, ↓reduceIte, add_zero,
      zero_add] <;> decide

lemma flip_term (σ : Fin L → Bool) (x y : Fin L × Fin 2) :
    (if (pairEquiv L x < pairEquiv L y ↔
        cube σ (pairEquiv L x) < cube σ (pairEquiv L y)) then (0 : ZMod 2) else 1) =
      pairFlip (fun j => if σ j then (1 : ZMod 2) else 0) x y := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  simp only [cube_apply, pairFlip, Matrix.of_apply, Fin.lt_def, pairEquiv_val]
  by_cases hab : a = b
  · subst hab
    cases hσ : σ a <;> fin_cases u <;> fin_cases v <;> simp
  · have hv : a.val ≠ b.val := fun e => hab (Fin.ext e)
    cases hσa : σ a <;> cases hσb : σ b <;> fin_cases u <;> fin_cases v <;>
      simp [hab] <;> omega

lemma inversionMatrix_cube_mul (σ : Fin L → Bool) (π : Perm (Fin (L * 2))) (i j : Fin (L * 2)) :
    inversionMatrix (cube σ * π) i j =
      inversionMatrix π (cube σ i) (cube σ j) +
        (if (i < j ↔ cube σ i < cube σ j) then 0 else 1) := by
  simp only [inversionMatrix, Matrix.of_apply, mul_inv_rev, cube_inv, Perm.mul_apply]
  exact xor_ite_add _ _ _

lemma pairFlip_submatrix_flipPerm (σ : Fin L → Bool) (b : Fin L → ZMod 2) :
    (pairFlip b).submatrix (flipPerm σ) (flipPerm σ) = pairFlip b := by
  ext x y
  obtain ⟨a, u⟩ := x
  obtain ⟨c, v⟩ := y
  simp only [Matrix.submatrix_apply, pairFlip, Matrix.of_apply, flipPerm,
    Equiv.prodCongrRight_apply]
  by_cases hac : a = c
  · subst hac
    cases hσ : σ a <;> fin_cases u <;> fin_cases v <;> simp
  · simp [hac]

/-- Flipping the pairs selected by `σ` changes the determinant of the inversion matrix of a row
exactly by the paired flip of the inversion matrix on the pair coordinates. -/
theorem det_inversionMatrix_cube_mul (σ : Fin L → Bool) (π : Perm (Fin (L * 2))) :
    Matrix.det (inversionMatrix (cube σ * π)) =
      Matrix.det (pairInv π + pairFlip (fun j => if σ j then (1 : ZMod 2) else 0)) := by
  have h1 : Matrix.det (inversionMatrix (cube σ * π)) =
      Matrix.det ((inversionMatrix (cube σ * π)).submatrix (pairEquiv L) (pairEquiv L)) :=
    (Matrix.det_submatrix_equiv_self (pairEquiv L) _).symm
  have h2 : (inversionMatrix (cube σ * π)).submatrix (pairEquiv L) (pairEquiv L) =
      (pairInv π + pairFlip (fun j => if σ j then (1 : ZMod 2) else 0)).submatrix
        (flipPerm σ) (flipPerm σ) := by
    ext x y
    have hf := congrFun (congrFun (pairFlip_submatrix_flipPerm σ
      (fun j => if σ j then (1 : ZMod 2) else 0)) x) y
    simp only [Matrix.submatrix_apply] at hf
    simp only [Matrix.submatrix_apply, Matrix.add_apply]
    rw [inversionMatrix_cube_mul, flip_term, cube_pairEquiv, cube_pairEquiv, hf]
    rfl
  rw [h1, h2, Matrix.det_submatrix_equiv_self]

/-- Some cube vertex makes the inversion matrix of the relative row invertible. -/
theorem exists_cube_isUnit_det (π : Perm (Fin (L * 2))) :
    ∃ σ : Fin L → Bool, IsUnit (Matrix.det (inversionMatrix (cube σ * π))) := by
  obtain ⟨b, hb⟩ := exists_isUnit_det_add_pairFlip (Fin L) (pairInv π) (pairInv_transpose π)
    (pairInv_diag π)
  refine ⟨fun j => decide (b j = 1), ?_⟩
  rw [det_inversionMatrix_cube_mul]
  have hb' : (fun j => if decide (b j = 1) = true then (1 : ZMod 2) else 0) = b := by
    funext j
    have : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
    exact this (b j)
  rw [hb']
  exact hb

/-- Christie's formula for the distance from a row to a cube vertex. -/
lemma within_blockInterchange_cube_iff (π : Perm (Fin (L * 2))) (σ : Fin L → Bool) (d : ℕ) :
    within (.moves .blockInterchange) (permWord π) (permWord (cube σ)) d = true ↔
      moveCount (cutPerm (cube σ * π)) ≤ 2 * d := by
  have h := within_permWord_relabel .blockInterchange (cube σ)⁻¹ π (cube σ) d
  rw [inv_mul_cancel, cube_inv] at h
  rw [← h, within_blockInterchange_identity_iff]
  have : cutPerm (cube σ * π) = ((successor (cube σ * π))⁻¹ * referenceCycle (L * 2))⁻¹ := by
    simp [cutPerm]
  rw [this, moveCount_inv]

lemma moveCount_cutPerm_of_isUnit_det {n : ℕ} (g : Perm (Fin n))
    (h : IsUnit (Matrix.det (inversionMatrix g))) : moveCount (cutPerm g) = n := by
  have hq : cycleQuotientCount (cutPerm g) = 1 := by
    unfold cycleQuotientCount
    have : Unique (Quotient (Equiv.Perm.SameCycle.setoid (cutPerm g))) :=
      ⟨⟨Quotient.mk _ 0⟩, fun q => Quotient.inductionOn q fun z =>
        Quotient.sound (sameCycle_zero_of_isUnit_det g h z).symm⟩
    exact Nat.card_unique
  simp [moveCount, hq]

lemma cubeDist_add_cubeDist_not (σ b : Fin L → Bool) :
    cubeDist σ (fun j => !b j) + cubeDist σ b = L := by
  unfold cubeDist
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
    (fun j => σ j ≠ b j)
  have h2 : (Finset.univ.filter fun j => σ j ≠ !b j) =
      Finset.univ.filter fun j => ¬ (σ j ≠ b j) := by
    apply Finset.filter_congr
    intro j _
    cases σ j <;> cases b j <;> simp
  rw [h2, add_comm, h]
  simp

/-- **Retraction onto the cube for block interchanges.** Every row `π` is at least as far, in
block interchanges, from each cube vertex `σ` as some single cube vertex `t` is in the Hamming
distance. -/
theorem cube_retraction (π : Perm (Fin (L * 2))) :
    ∃ t : Fin L → Bool, ∀ (σ : Fin L → Bool) (d : ℕ),
      within (.moves .blockInterchange) (permWord π) (permWord (cube σ)) d = true →
        cubeDist σ t ≤ d := by
  obtain ⟨b, hb⟩ := exists_cube_isUnit_det π
  refine ⟨fun j => !b j, fun σ d hd => ?_⟩
  have h1 : within (.moves .blockInterchange) (permWord π) (permWord (cube b))
      (d + cubeDist σ b) = true :=
    within_trans .blockInterchange hd (within_cube_cube .blockInterchange σ b)
  rw [within_blockInterchange_cube_iff, moveCount_cutPerm_of_isUnit_det _ hb] at h1
  have h2 := cubeDist_add_cubeDist_not σ b
  omega

end Cslib.Complexity.PermutationConsensus.ClosestSearch
