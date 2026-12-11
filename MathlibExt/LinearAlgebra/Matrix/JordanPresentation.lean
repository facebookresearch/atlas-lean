/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Reading a labelled Jordan-chain basis from a change of coordinates

The columns are labelled by the given block and chain position; the theorem does not choose
another presentation or assume that different blocks have different eigenvalues.
-/

namespace Matrix

open Module
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)

variable {K n ι : Type*} [Field K] [DecidableEq n] [DecidableEq ι]

private abbrev labelledJordan (d : ι → ℕ) (μ : ι → K) (e : (Σ i, Fin (d i + 1)) ≃ n) :=
  reindex e e (blockDiagonal' fun i => jordanBlock (d i + 1) (μ i))

private lemma first_column (d : ι → ℕ) (μ : ι → K) (e : (Σ i, Fin (d i + 1)) ≃ n) (i : ι) :
    (labelledJordan d μ e).col (e ⟨i, 0⟩) = μ i • Pi.single (e ⟨i, 0⟩) 1 := by
  classical
  funext k; obtain ⟨⟨i', j⟩, rfl⟩ := e.surjective k
  simp only [labelledJordan, col_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, e.injective.eq_iff]
  by_cases hi : i' = i
  · subst i'; by_cases hj : j = 0 <;> simp [jordanBlock, hj, eq_comm]
  · simp [blockDiagonal'_apply_ne _ _ _ hi, hi]

private lemma next_column (d : ι → ℕ) (μ : ι → K) (e : (Σ i, Fin (d i + 1)) ≃ n)
    (i : ι) (j : Fin (d i)) :
    (labelledJordan d μ e).col (e ⟨i, j.succ⟩) = μ i • Pi.single (e ⟨i, j.succ⟩) 1 +
      Pi.single (e ⟨i, j.castSucc⟩) 1 := by
  classical
  funext k; obtain ⟨⟨i', t⟩, rfl⟩ := e.surjective k
  simp only [labelledJordan, col_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply, e.injective.eq_iff]
  by_cases hi : i' = i
  · subst i'
    have hj : j.succ ≠ j.castSucc := fun h => by have := congrArg Fin.val h; simp at this
    by_cases h₁ : t = j.castSucc
    · subst t; simp [jordanBlock, Ne.symm hj]
    · have hval : t.val ≠ j.val := fun h => h₁ (Fin.ext h)
      by_cases h₂ : t = j.succ
      · subst t; simp [jordanBlock, hj]
      · simp [jordanBlock, hval, h₁, h₂]
  · simp [blockDiagonal'_apply_ne _ _ _ hi, hi]

/-- **Jordan presentations and their labelled chain bases.**
Let $A,P$ be square matrices over a field. Fix a family of Jordan blocks with eigenvalues
$\mu_i$ and lengths $d_i+1$, and label the coordinate indices by their chain positions $(i,j)$.
Let $J$ be the resulting block matrix. Then $P$ is invertible and $AP=PJ$ if and only if its
columns in the specified order form a basis $b_{i,j}$ satisfying $Ab_{i,0}=\mu_i b_{i,0}$ and
$Ab_{i,j+1}=\mu_i b_{i,j+1}+b_{i,j}$. The eigenvalues need not be distinct.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., §8C,
[8.44, p. 322](https://linear.axler.net/LADR4e.pdf#page=336), for the Jordan-basis block
convention. The equivalence for a prescribed change of coordinates and labels over any
field is derived here. -/
public theorem isUnit_intertwines_jordan_iff_chainBasis [Fintype n] (A P : Matrix n n K) (d : ι → ℕ)
    (μ : ι → K) (e : (Σ i, Fin (d i + 1)) ≃ n) :
    (IsUnit P ∧ A * P = P * reindex e e (blockDiagonal' fun i => jordanBlock (d i + 1) (μ i))) ↔
      ∃ b : Basis (Σ i, Fin (d i + 1)) K (n → K), (∀ t, b t = P.col (e t)) ∧
        (∀ i, A.mulVecLin (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩) ∧ ∀ i (j : Fin (d i)),
          A.mulVecLin (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩ := by
  classical
  let := Fintype.ofEquiv n e.symm
  let J := labelledJordan d μ e
  let v (t : Σ i, Fin (d i + 1)) := P.col (e t)
  have h₀ (i) : (P * J).col (e ⟨i, 0⟩) = μ i • v ⟨i, 0⟩ := by
    rw [col_mul_eq_mulVec_col, first_column, mulVec_smul, mulVec_single_one]
  have hs (i) (j : Fin (d i)) : (P * J).col (e ⟨i, j.succ⟩) =
      μ i • v ⟨i, j.succ⟩ + v ⟨i, j.castSucc⟩ := by
    rw [col_mul_eq_mulVec_col, next_column, mulVec_add, mulVec_smul, mulVec_single_one,
      mulVec_single_one]
  constructor
  · rintro ⟨hP, hAP⟩
    have hv : LinearIndependent K v := (linearIndependent_col_iff_isUnit.mpr hP).comp e e.injective
    have hcard : Fintype.card (Σ i, Fin (d i + 1)) = finrank K (n → K) :=
      (Fintype.card_congr e).trans (finrank_fintype_fun_eq_card K).symm
    let b := basisOfLinearIndependentOfCardEqFinrank' v hv hcard
    have hb (t) : b t = v t := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv hcard) t
    refine ⟨b, hb, fun i => ?_, fun i j => ?_⟩
    · simp only [hb]; exact (congrArg (fun M : Matrix n n K => M.col (e ⟨i, 0⟩)) hAP).trans (h₀ i)
    · simp only [hb]; exact (congrArg (fun M : Matrix n n K => M.col (e ⟨i, j.succ⟩)) hAP).trans
        (hs i j)
  · rintro ⟨b, hb, hstart, hnext⟩
    have heq : (fun t => b (e.symm t)) = P.col := funext fun t => (hb _).trans (by simp)
    have hind := b.linearIndependent.comp e.symm e.symm.injective
    refine ⟨linearIndependent_col_iff_isUnit.mp (heq ▸ hind), ?_⟩
    apply Matrix.ext; intro x y; obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective y
    apply congrFun (a := x)
    change (A * P).col (e ⟨i, j⟩) = (P * J).col (e ⟨i, j⟩)
    refine Fin.cases ?_ (fun t => ?_) j
    · rw [h₀]; simpa only [hb, col_mul_eq_mulVec_col, mulVecLin_apply, v] using hstart i
    · rw [hs]; simpa only [hb, col_mul_eq_mulVec_col, mulVecLin_apply, v] using hnext i t

end Matrix
