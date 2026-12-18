/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Flipping the paired entries of an alternating matrix over `ZMod 2`

Index the rows and columns of a square matrix by `I × Fin 2`, so that `I` indexes a family of
disjoint pairs. For `b : I → ZMod 2`, `pairFlip b` adds `b i` to the two entries joining the
members of the pair `i`. An alternating matrix (symmetric with zero diagonal) over `ZMod 2` can
always be made invertible by such a flip: eliminate one pair at a time, choosing the flip that
makes its `2 × 2` block `[[0, 1], [1, 0]]`; the Schur complement is again alternating and the
remaining flips act on it unchanged.
-/

@[expose] public section

namespace MetaMathlibExt

open Matrix

/-- Add `b i` to the two entries joining the members of the pair `i`. -/
def pairFlip {I : Type} [DecidableEq I] (b : I → ZMod 2) :
    Matrix (I × Fin 2) (I × Fin 2) (ZMod 2) :=
  Matrix.of fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then b x.1 else 0

/-- Splitting off one pair from `Option I × Fin 2`. -/
def optionPairEquiv (I : Type) : Option I × Fin 2 ≃ Fin 2 ⊕ (I × Fin 2) :=
  ((Equiv.optionEquivSumPUnit.{0, 0} I).prodCongr (Equiv.refl (Fin 2))).trans <|
    (Equiv.sumProdDistrib I PUnit.{1} (Fin 2)).trans <|
      ((Equiv.refl (I × Fin 2)).sumCongr (Equiv.punitProd.{0, 0} (Fin 2))).trans
        (Equiv.sumComm _ _)

lemma optionPairEquiv_symm_inl (I : Type) (i : Fin 2) :
    (optionPairEquiv I).symm (Sum.inl i) = (none, i) := rfl

lemma optionPairEquiv_symm_inr (I : Type) (x : I × Fin 2) :
    (optionPairEquiv I).symm (Sum.inr x) = (some x.1, x.2) := rfl

/-- The block `[[0, 1], [1, 0]]`. -/
def swapBlock : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]

lemma swapBlock_mul_self : swapBlock * swapBlock = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapBlock, Matrix.mul_apply, Fin.sum_univ_two]

instance : Invertible swapBlock := ⟨swapBlock, swapBlock_mul_self, swapBlock_mul_self⟩

lemma invOf_swapBlock : ⅟swapBlock = swapBlock := by
  rw [invOf_eq_right_inv swapBlock_mul_self]

lemma isUnit_det_swapBlock : IsUnit (swapBlock.det) := by
  have : swapBlock.det = 1 := by simp [swapBlock, Matrix.det_fin_two_of]
  rw [this]; exact isUnit_one


lemma reindex_optionPair {I : Type}
    (A : Matrix (Option I × Fin 2) (Option I × Fin 2) (ZMod 2)) :
    Matrix.reindex (optionPairEquiv I) (optionPairEquiv I) A =
      Matrix.fromBlocks (Matrix.of fun i j => A (none, i) (none, j))
        (Matrix.of fun i y => A (none, i) (some y.1, y.2))
        (Matrix.of fun x j => A (some x.1, x.2) (none, j))
        (Matrix.of fun x y => A (some x.1, x.2) (some y.1, y.2)) := by
  ext (i | x) (j | y) <;> rfl

open scoped Classical in
/-- An alternating matrix over `ZMod 2` indexed by `I × Fin 2` becomes invertible after adding a
suitable flip of its paired entries. -/
theorem exists_isUnit_det_add_pairFlip_aux (I : Type) [Fintype I]
    (A : Matrix (I × Fin 2) (I × Fin 2) (ZMod 2)) (hA : Aᵀ = A) (hd : ∀ x, A x x = 0) :
    ∃ b : I → ZMod 2, IsUnit (A + pairFlip b).det := by
  revert A
  refine Fintype.induction_empty_option (P := fun I _ => ∀ (A : Matrix (I × Fin 2) (I × Fin 2)
    (ZMod 2)), Aᵀ = A → (∀ x, A x x = 0) → ∃ b : I → ZMod 2, IsUnit (A + pairFlip b).det)
    ?_ ?_ ?_ I
  · intro α β _ e ih A hA hd
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let f : β × Fin 2 ≃ α × Fin 2 := e.symm.prodCongr (Equiv.refl _)
    obtain ⟨b, hb⟩ := ih (Matrix.reindex f f A) (by
        ext x y
        simpa [Matrix.reindex_apply] using (congrFun (congrFun hA (f.symm y)) (f.symm x)).symm)
      (by intro x; simp [Matrix.reindex_apply, hd])
    refine ⟨b ∘ e.symm, ?_⟩
    have h : Matrix.reindex f f (A + pairFlip (b ∘ e.symm)) =
        Matrix.reindex f f A + pairFlip b := by
      ext x y
      simp [Matrix.reindex_apply, pairFlip, f]
    rw [← Matrix.det_reindex_self f, h]
    exact hb
  · intro A _ _
    exact ⟨fun _ => 0, by simp [Matrix.det_isEmpty]⟩
  · intro α hα ih A hA hd
    have hs : ∀ i j, A i j = A j i := fun i j => (congrFun (congrFun hA i) j).symm
    -- blocks
    let A12 : Matrix (Fin 2) (α × Fin 2) (ZMod 2) :=
      Matrix.of fun i y => A (none, i) (some y.1, y.2)
    let A21 : Matrix (α × Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun x j => A (some x.1, x.2) (none, j)
    let A22 : Matrix (α × Fin 2) (α × Fin 2) (ZMod 2) :=
      Matrix.of fun x y => A (some x.1, x.2) (some y.1, y.2)
    let S0 : Matrix (α × Fin 2) (α × Fin 2) (ZMod 2) := A22 - A21 * swapBlock * A12
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hS0 : S0ᵀ = S0 := by
      ext x y
      simp only [S0, A22, A21, A12, Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, swapBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.of_apply]
      rw [hs (some y.1, y.2) (some x.1, x.2), hs (some y.1, y.2) (none, 0),
        hs (some y.1, y.2) (none, 1), hs (none, 0) (some x.1, x.2), hs (none, 1) (some x.1, x.2)]
      simp
      ring
    have hS0d : ∀ x, S0 x x = 0 := by
      intro x
      simp only [S0, A22, A21, A12, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, swapBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.of_apply]
      rw [hs (none, 0) (some x.1, x.2), hs (none, 1) (some x.1, x.2), hd]
      simp
      linear_combination (A (some x.1, x.2) (none, 0) * A (some x.1, x.2) (none, 1)) * h2
    obtain ⟨b', hb'⟩ := ih S0 hS0 hS0d
    refine ⟨fun o => o.elim (A (none, 0) (none, 1) + 1) b', ?_⟩
    have hblock : Matrix.reindex (optionPairEquiv α) (optionPairEquiv α)
        (A + pairFlip (fun o : Option α => o.elim (A (none, 0) (none, 1) + 1) b')) =
        Matrix.fromBlocks swapBlock A12 A21 (A22 + pairFlip b') := by
      rw [Matrix.reindex_apply]
      ext (i | x) (j | y)
      · fin_cases i <;> fin_cases j <;>
          simp only [pairFlip, ne_eq, Fin.isValue, Fin.zero_eta, Fin.mk_one, submatrix_apply,
            optionPairEquiv_symm_inl, Matrix.add_apply, hd, of_apply, not_true_eq_false, and_false,
            ↓reduceIte, add_zero, swapBlock, fromBlocks_apply₁₁, cons_val', cons_val_zero,
            cons_val_fin_one, cons_val_one, zero_ne_one, one_ne_zero, not_false_eq_true,
            and_self, Option.elim_none] <;>
          first
            | linear_combination (A (none, 0) (none, 1)) * h2
            | (rw [hs (none, 1) (none, 0)]; linear_combination (A (none, 0) (none, 1)) * h2)
      · simp [A12, pairFlip, optionPairEquiv_symm_inl, optionPairEquiv_symm_inr]
      · simp [A21, pairFlip, optionPairEquiv_symm_inl, optionPairEquiv_symm_inr]
      · simp [A22, pairFlip, optionPairEquiv_symm_inr]
    have hu : IsUnit (Matrix.fromBlocks swapBlock A12 A21 (A22 + pairFlip b')).det := by
      rw [Matrix.det_fromBlocks₁₁, invOf_swapBlock]
      refine isUnit_det_swapBlock.mul ?_
      have h : A22 + pairFlip b' - A21 * swapBlock * A12 = S0 + pairFlip b' := by
        simp only [S0]; abel
      rw [h]
      exact hb'
    have hdet := Matrix.det_reindex_self (optionPairEquiv α)
      (A + pairFlip (fun o : Option α => o.elim (A (none, 0) (none, 1) + 1) b'))
    rw [hblock] at hdet
    convert (congrArg IsUnit hdet).mp hu

/-- An alternating matrix over `ZMod 2` indexed by `I × Fin 2` becomes invertible after adding a
suitable flip of its paired entries. -/
theorem exists_isUnit_det_add_pairFlip (I : Type) [Fintype I] [DecidableEq I]
    (A : Matrix (I × Fin 2) (I × Fin 2) (ZMod 2)) (hA : Aᵀ = A) (hd : ∀ x, A x x = 0) :
    ∃ b : I → ZMod 2, IsUnit (A + pairFlip b).det := by
  obtain ⟨b, hb⟩ := exists_isUnit_det_add_pairFlip_aux I A hA hd
  exact ⟨b, by convert hb⟩

end MetaMathlibExt
