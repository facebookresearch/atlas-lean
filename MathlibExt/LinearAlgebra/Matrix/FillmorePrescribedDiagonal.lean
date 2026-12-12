/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases

/-!
# Prescribing a diagonal within a similarity class

For a fixed nonscalar matrix, the trace is the only constraint on its diagonal after a change of
basis. A nonzero off-diagonal pivot permits two elementary conjugations: the first puts a one
off the diagonal in the trailing corner, and the second prescribes the first diagonal entry.
The trailing corner remains nonscalar, so induction applies over the original field.
-/

namespace Matrix

private theorem exists_conj_entry_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (A : Matrix ι ι K) {r s i j : ι} (hrs : r ≠ s) (hij : i ≠ j) :
    ∃ P : GeneralLinearGroup ι K, (P.val * A * (P⁻¹).val) r s = A i j := by
  obtain ⟨σ, hr, hs⟩ := MulAction.is_two_pretransitive_iff.mp
    (Equiv.Perm.isMultiplyPretransitive ι 2) hrs hij
  change σ r = i at hr
  change σ s = j at hs
  let P : GeneralLinearGroup ι K :=
    ⟨σ.permMatrix K, (σ⁻¹).permMatrix K, by rw [← permMatrix_mul]; simp,
      by rw [← permMatrix_mul]; simp⟩
  refine ⟨P, ?_⟩
  change (σ.permMatrix K * A * (σ⁻¹).permMatrix K) r s = A i j
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  exact congrArg₂ A hr hs

/-- A nonscalar matrix is similar to one with nonzero entry in row `1`, column `0`. -/
private theorem exists_conj_one_zero_ne_zero {K : Type*} [Field K] (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (hA : ∀ c : K, A ≠ c • 1) :
    ∃ P : GeneralLinearGroup (Fin (n + 2)) K, (P.val * A * (P⁻¹).val) 1 0 ≠ 0 := by
  classical
  have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
  by_cases h : ∃ i j, i ≠ j ∧ A i j ≠ 0
  · obtain ⟨i, j, hij, ha⟩ := h
    obtain ⟨P, hP⟩ := exists_conj_entry_eq A h10 hij
    exact ⟨P, hP.trans_ne ha⟩
  push Not at h
  have hd : ∃ i, A 0 0 ≠ A i i := by
    by_contra! hc
    apply hA (A 0 0)
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simpa using (hc i).symm
    · simp [hij, h i j hij]
  obtain ⟨i, hi⟩ := hd
  have hi0 : i ≠ 0 := fun e ↦ hi (e ▸ rfl)
  let T := GeneralLinearGroup.transvection i 0 hi0 (1 : K)
  have ht : (T.val * A * (T⁻¹).val) i 0 ≠ 0 := by
    change (transvection i 0 (1 : K) * A * transvection i 0 (-1 : K)) i 0 ≠ 0
    simpa [h i 0 hi0, h 0 i hi0.symm, ← sub_eq_add_neg] using sub_ne_zero.mpr hi
  obtain ⟨P, hP⟩ := exists_conj_entry_eq (T.val * A * (T⁻¹).val) h10 hi0
  refine ⟨P * T, ?_⟩
  simpa only [_root_.mul_inv_rev, Units.val_mul, mul_assoc] using hP.trans_ne ht

variable {K : Type*} [Field K]

private lemma conj_transvection_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (i j : ι) (hij : i ≠ j) (x : K) :
    let S := GeneralLinearGroup.transvection i j hij x
    S.val * A * (S⁻¹).val = transvection i j x * A * transvection i j (-x) := rfl

/-- The head shear also fixes every entry outside row `0` and column `1`. -/
private lemma exists_head_shear (n : ℕ) (A : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (h : A 1 0 ≠ 0) (a : K) :
    ∃ P : GL (Fin (n + 2)) K, let B := P.val * A * (P⁻¹).val
      B 0 0 = a ∧ ∀ i j, i ≠ 0 → j ≠ 1 → B i j = A i j := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  let x := (a - A 0 0) / A 1 0
  refine ⟨GeneralLinearGroup.transvection 0 1 h01 x, ?_⟩
  dsimp only
  rw [conj_transvection_eq]
  constructor
  · rw [mul_transvection_apply_of_ne _ _ _ _ h01, transvection_mul_apply_same]
    rw [show x = (a - A 0 0) / A 1 0 from rfl, div_mul_cancel₀ _ h]
    abel
  · intro i j hi hj
    simp [hi, hj]

/-- In dimension at least three the same prescription can leave the trailing corner nonscalar. -/
private theorem exists_conj_head_nonscalar_tail_of_pivot (n : ℕ)
    (A : Matrix (Fin (n + 3)) (Fin (n + 3)) K) (h : A 1 0 ≠ 0) (a : K) :
    ∃ P : GL (Fin (n + 3)) K, let B := P.val * A * (P⁻¹).val
      B 0 0 = a ∧ ∀ c : K, B.submatrix Fin.succ Fin.succ ≠ c • 1 := by
  have h01 : (0 : Fin (n + 3)) ≠ 1 := Fin.zero_ne_one
  have h02 : (0 : Fin (n + 3)) ≠ 2 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
  -- First make the future corner's `(0,1)` entry equal to one.
  let x := (A 1 2 - 1) / A 1 0
  let S := GeneralLinearGroup.transvection 0 2 h02 x
  let C := S.val * A * (S⁻¹).val
  have hp : C 1 0 = A 1 0 := by
    simp [C, S, conj_transvection_eq, h02, h01.symm]
  have hc : C 1 2 = 1 := by
    simp only [C, S, conj_transvection_eq, mul_transvection_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ h01.symm, neg_mul, x, div_mul_cancel₀ _ h]
    abel
  -- The head shear fixes `(1,2)`, since it touches only row `0` and column `1`.
  obtain ⟨T, ht, hfix⟩ := exists_head_shear (n + 1) C (hp ▸ h) a
  refine ⟨T * S, ?_⟩
  have hm : (T * S).val * A * ((T * S)⁻¹).val = T.val * C * (T⁻¹).val := by
    change T.val * S.val * A * ((S⁻¹).val * (T⁻¹).val) = _
    simp only [C, mul_assoc]
  dsimp only
  rw [hm]
  refine ⟨ht, ?_⟩
  intro c heq
  have he := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) K => M 0 1) heq
  have he0 : (T.val * C * (T⁻¹).val) 1 2 = 0 := by
    simpa [submatrix_apply, smul_apply, one_apply, Fin.zero_ne_one] using he
  rw [hfix 1 2 h01.symm h12.symm, hc] at he0
  exact one_ne_zero he0

/-- A change of basis on the successor-indexed corner lifts to a conjugation of the
whole matrix that fixes the `(0, 0)` entry, even when the off-diagonal blocks are nonzero. -/
private theorem exists_GL_conj_succ_corner {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Q : GeneralLinearGroup (Fin n) K) :
    ∃ P : GeneralLinearGroup (Fin (n + 1)) K,
      let B := P.val * A * (P⁻¹).val
      B 0 0 = A 0 0 ∧
        B.submatrix Fin.succ Fin.succ = Q.val * A.submatrix Fin.succ Fin.succ * (Q⁻¹).val := by
  let lift (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Fin.cases (Fin.cases 1 fun _ => 0) fun i => Fin.cases 0 (X i)
  have lift_cancel (X Y : Matrix (Fin n) (Fin n) K) (h : X * Y = 1) : lift X * lift Y = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [lift]
    · simp [lift, (Fin.succ_ne_zero j).symm]
    · simp [lift]
    · simpa [lift, Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) h
  let P : GeneralLinearGroup (Fin (n + 1)) K :=
    ⟨lift Q.val, lift (Q⁻¹).val, lift_cancel _ _ Q.val_inv, lift_cancel _ _ Q.inv_val⟩
  refine ⟨P, ?_, ?_⟩
  · change (lift Q.val * A * lift (Q⁻¹).val) 0 0 = A 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [lift]
  · ext i j
    change (lift Q.val * A * lift (Q⁻¹).val) i.succ j.succ = _
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix_apply]
    simp [lift]

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) K
private abbrev conjugateBy {n : ℕ} (P : GeneralLinearGroup (Fin n) K) (A : Square (K := K) n) :=
  P.val * A * (P⁻¹).val
private theorem conjugate_mul {n : ℕ} (P Q : GeneralLinearGroup (Fin n) K) (A : Square (K := K) n) :
    conjugateBy (P * Q) A = conjugateBy P (conjugateBy Q A) := by simp [conjugateBy, mul_assoc]

private theorem fillmore_positive (n : ℕ)
    (A : Square (K := K) (n + 2)) (hA : ∀ c : K, A ≠ c • 1) (d : Fin (n + 2) → K)
    (hd : ∑ i, d i = A.trace) :
    ∃ P : GeneralLinearGroup (Fin (n + 2)) K, (conjugateBy P A).diag = d := by
  induction n with
  | zero =>
    obtain ⟨S, hS⟩ := exists_conj_one_zero_ne_zero 0 A hA
    obtain ⟨Q, hQ, _⟩ := exists_head_shear 0 _ hS (d 0)
    let P := Q * S
    have hP : conjugateBy P A 0 0 = d 0 := by simpa only [P, conjugate_mul] using hQ
    have htr := Matrix.trace_units_conj P A
    change (conjugateBy P A).trace = A.trace at htr
    rw [← hd] at htr
    change (∑ i : Fin 2, (conjugateBy P A) i i) = ∑ i, d i at htr
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hP] at htr
    refine ⟨P, funext (Fin.cases hP ?_)⟩
    intro i; fin_cases i; exact add_left_cancel htr
  | succ n ih =>
    obtain ⟨S, hS⟩ := exists_conj_one_zero_ne_zero (n + 1) A hA
    obtain ⟨Q, h0, hB⟩ := exists_conj_head_nonscalar_tail_of_pivot n (conjugateBy S A) hS (d 0)
    let B := conjugateBy Q (conjugateBy S A)
    let C := B.submatrix Fin.succ Fin.succ
    have htr : B.trace = A.trace := (Matrix.trace_units_conj Q (conjugateBy S A)).trans
      (Matrix.trace_units_conj S A)
    have hs : ∑ i : Fin (n + 2), d i.succ = C.trace := by
      rw [← htr] at hd
      change _ = ∑ i, B i i at hd
      rw [Fin.sum_univ_succ d, Fin.sum_univ_succ (fun i => B i i),
        show B 0 0 = d 0 from h0] at hd
      exact add_left_cancel hd
    obtain ⟨R, hR⟩ := ih C hB (d ∘ Fin.succ) hs
    obtain ⟨U, hU0, hU⟩ := exists_GL_conj_succ_corner B R
    refine ⟨U * (Q * S), ?_⟩
    rw [conjugate_mul, conjugate_mul]; change (conjugateBy U B).diag = d
    funext i
    refine Fin.cases (hU0.trans h0) (fun j => ?_) i
    exact (congrFun (congrFun hU j) j).trans (congrFun hR j)

private theorem exists_prescribed_diagonal_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ c : K, A ≠ c • 1) (d : Fin n → K) (hd : ∑ i, d i = A.trace) :
    ∃ P : GeneralLinearGroup (Fin n) K, (P.val * A * (P⁻¹).val).diag = d := by
  match n with
  | 0 => exact (hA 0 (Subsingleton.elim _ _)).elim
  | 1 =>
    exfalso; apply hA (A 0 0)
    ext i j; fin_cases i; fin_cases j; simp
  | n + 2 => exact fillmore_positive n A hA d hd

/-- **Prescribed diagonals of a fixed nonscalar matrix over a field (Fillmore's theorem).**
Let $A$ be a nonscalar square matrix over any field. A family $d$ indexed by its rows is the
exact diagonal of $PAP^{-1}$ for some invertible $P$ over the same field if and only if its sum
is the trace of $A$. No assumption on the characteristic polynomial or the size of the field is
needed. The starting matrix is fixed, not merely its eigenvalues.

Source: R. Velasco Olalla, *A new proof of Fillmore's theorem for integer matrices*,
Proyecciones 41 (2022), 933–940, [DOI](https://doi.org/10.22199/issn.0717-6279-5324),
[Theorem 1.1, p. 934](https://www.scielo.cl/pdf/proy/v41n4/0716-0917-proy-41-04-933.pdf#page=2).
The field theorem is attributed there to P. A. Fillmore. The converse follows from trace
invariance; the formulation for any finite index type is derived here. -/
public theorem exists_diag_units_conj_iff_of_nonscalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : ∀ c : K, A ≠ c • 1) (d : ι → K) :
    (∃ P : GeneralLinearGroup ι K, (P.val * A * (P⁻¹).val).diag = d) ↔
      ∑ i, d i = A.trace := by
  classical
  constructor
  · rintro ⟨P, rfl⟩
    exact Matrix.trace_units_conj P A
  · intro htrace
    let e := Fintype.equivFin ι
    let E := Matrix.reindexAlgEquiv K K e
    have hn (c : K) : E A ≠ c • 1 := by
      intro h
      exact hA c (E.injective (by simpa using h))
    have ht : ∑ i, d (e.symm i) = (E A).trace := by
      change ∑ i, d (e.symm i) = ∑ i, A (e.symm i) (e.symm i)
      exact (e.symm.sum_comp d).trans (htrace.trans (e.symm.sum_comp A.diag).symm)
    obtain ⟨P, hP⟩ := exists_prescribed_diagonal_fin (E A) hn (d ∘ e.symm) ht
    let Q := Units.map E.symm.toMonoidHom P
    refine ⟨Q, ?_⟩
    have h : Q.val * A * (Q⁻¹).val = E.symm (P.val * E A * (P⁻¹).val) := by
      simp only [map_mul, AlgEquiv.symm_apply_apply]; rfl
    rw [h]; funext i
    change (P.val * E A * (P⁻¹).val) (e i) (e i) = d i
    simpa only [Matrix.diag_apply, Function.comp_apply, e.symm_apply_apply] using congrFun hP (e i)

end Matrix
