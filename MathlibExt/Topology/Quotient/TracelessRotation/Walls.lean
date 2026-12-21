/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.TracelessRotation.Stabilizers
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Tactic

/-!
# The marked orthogonal-plane stabilizers on the repeated-eigenvalue walls
-/

public noncomputable section
open Matrix Set Topology Function NNReal
namespace Topology.TracelessRotation

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "B" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G" => specialOrthogonalGroup (Fin 3) ℝ
local notation "O₂" => orthogonalGroup (Fin 2) ℝ

/-- **Block matrix.** The $3\times3$ matrix with the $2\times2$ block $U$ on the first two
coordinates, $z$ in the last diagonal entry, and zeros elsewhere. -/
@[expose]
def block (U : B) (z : ℝ) : M :=
  let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  (fromBlocks U 0 0 (diagonal (fun _ : Fin 1 => z))).submatrix e.symm e.symm

/-- **Upper-left block.** The $2\times2$ submatrix of $A$ on the first two coordinates. -/
@[expose]
def plane (A : M) : B := A.submatrix Fin.castSucc Fin.castSucc

lemma plane_block (U : B) (z : ℝ) : plane (block U z) = U := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma block_mul (U V : B) (x y : ℝ) : block U x * block V y = block (U*V) (x*y) := by
  simp [block,submatrix_mul_equiv,fromBlocks_multiply,diagonal_mul_diagonal]

private lemma block_transpose (U : B) (z : ℝ) : (block U z)ᵀ = block Uᵀ z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma block_det (U : B) (z : ℝ) : (block U z).det = U.det*z := by
  simp [block,det_fromBlocks_zero₂₁]

private lemma block_one : block 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma lift_ortho (U : O₂) : block U.val U.val.det ∈ G := by
  have h : U.val.det * U.val.det = 1 := by rcases det_sign U with h|h <;> simp [h]
  refine (mem_specialOrthogonalGroup_iff).mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_,?_⟩
  · rw [block_transpose,block_mul,h,(mem_orthogonalGroup_iff _ _).mp U.property,block_one]
  · rw [block_det,h]

lemma recover_block {A : M} (hA : A ∈ G) (e : A = block (plane A) (A 2 2)) :
    plane A ∈ O₂ ∧ A 2 2 = (plane A).det := by
  have mul := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp hA).1
  have det := (mem_specialOrthogonalGroup_iff.mp hA).2
  conv_lhs at mul => rw [e,block_transpose,block_mul]
  have k := congrArg plane mul; rw [plane_block] at k
  have zone := congrArg plane block_one; rw [plane_block] at zone; rw [← zone] at k
  have orth := (mem_orthogonalGroup_iff _ _).mpr k; refine ⟨orth,?_⟩
  conv_lhs at det => rw [e,block_det]
  rcases det_sign (⟨_,orth⟩ : O₂) with h|h <;> change (plane A).det = _ at h <;>
    rw [h] at det ⊢ <;> linarith

lemma reindex_so (e : Equiv.Perm (Fin 3)) {A : M} (hA : A ∈ G) : A.submatrix e e ∈ G := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_,?_⟩
  · rw [transpose_submatrix,submatrix_mul_equiv,(mem_orthogonalGroup_iff _ _).mp hA.1,
      submatrix_one_equiv]
  · rw [det_submatrix_equiv_self]; exact hA.2

/-- **Plane rotation inserted along a permutation.** For an orthogonal $2\times2$ matrix $U$, the
proper rotation `block U (det U)`, with coordinates reindexed by the permutation $e$. -/
@[expose]
def insertPlane (e : Equiv.Perm (Fin 3)) (U : O₂) : G :=
  ⟨(block U.val U.val.det).submatrix e.symm e.symm,reindex_so _ (lift_ortho U)⟩

lemma extract_insert (e : Equiv.Perm (Fin 3)) (U : O₂) :
    plane ((insertPlane e U).val.submatrix e e) = U.val := by simp [insertPlane,plane_block]

lemma insert_mul (e : Equiv.Perm (Fin 3)) (U V : O₂) : insertPlane e (U*V) =
    insertPlane e U * insertPlane e V := by
  apply Subtype.ext; change (block (U.val*V.val) (U.val*V.val).det).submatrix e.symm e.symm = _
  rw [det_mul,← block_mul]; symm; apply submatrix_mul_equiv

private lemma sparse (A : M) (a : A 0 2 = 0) (b : A 1 2 = 0) (c : A 2 0 = 0) (d : A 2 1 = 0) :
    A = block (plane A) (A 2 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact a | exact b | exact c | exact d

private lemma wall_test (u : ℝ≥0 × ℝ≥0) (e : Equiv.Perm (Fin 3))
    (pair : levels u (e 0) = levels u (e 1)) (ne : levels u (e 0) ≠ levels u (e 2)) (Q : G) :
    let A := Q.val.submatrix e e
    Q ∈ MulAction.stabilizer G (sectionMatrix u) ↔ A = block (plane A) (A 2 2) := by
  intro A; rw [block_test]; constructor
  · intro h; have ne' : levels u (e 1) ≠ levels u (e 2) := pair ▸ ne
    exact sparse A (h _ _ ne) (h _ _ ne') (h _ _ ne.symm) (h _ _ ne'.symm)
  · intro h i j; obtain ⟨i,rfl⟩ := e.surjective i; obtain ⟨j,rfl⟩ := e.surjective j
    change _ → A i j = 0; rw [h]; intro diff; fin_cases i <;> fin_cases j <;>
      first | rfl | exact (diff rfl).elim | exact (diff pair).elim | exact (diff pair.symm).elim

private lemma assembled (u : ℝ≥0 × ℝ≥0) (e : Equiv.Perm (Fin 3))
    (pair : levels u (e 0) = levels u (e 1)) (ne : levels u (e 0) ≠ levels u (e 2)) (U : O₂) :
    insertPlane e U ∈ MulAction.stabilizer G (sectionMatrix u) := by
  apply (wall_test u e pair ne _).mpr
  simp [insertPlane,plane_block]; rfl

/-- **A repeated eigenplane gives the full orthogonal plane group as the rotation stabilizer.**
For an ordered traceless symmetric three-by-three representative with exactly two equal
levels, reorder its axes so those two come first. Its stabilizer is isomorphic as a topological
group to $O(2)$, not just $SO(2)$: a plane isometry $U$ extends on the simple line by $\det U$.

Source: Computing the isotropy groups is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.10x, printed p. 158.
The marked plane restriction is derived here. -/
def wall_chart (u : ℝ≥0 × ℝ≥0) (e : Equiv.Perm (Fin 3)) (pair : levels u (e 0) = levels u (e 1))
    (ne : levels u (e 0) ≠ levels u (e 2)) :
    ContinuousMulEquiv O₂ (MulAction.stabilizer G (sectionMatrix u)) where
  toFun U := ⟨insertPlane e U,assembled u e pair ne U⟩
  invFun q := ⟨plane (q.val.val.submatrix e e), (recover_block (reindex_so e q.val.property)
    ((wall_test _ _ pair ne _).mp q.property)).1⟩
  left_inv U := Subtype.ext (extract_insert e U)
  right_inv q := by
    apply Subtype.ext; apply Subtype.ext
    let A := q.val.val.submatrix e e
    have h := (wall_test _ _ pair ne _).mp q.property
    have last :=  (recover_block (reindex_so e q.val.property) h).2
    change (block (plane A) (plane A).det).submatrix e.symm e.symm = q.val.val
    rw [← last,← h]; simp
  map_mul' U V := Subtype.ext (insert_mul e U V)
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    have entry (i j : Fin 2) : Continuous (fun U : O₂ => U.val i j) :=
      continuous_subtype_val.matrix_elem i j
    have det : Continuous (fun U : O₂ => U.val.det) := continuous_subtype_val.matrix_det
    apply Continuous.matrix_submatrix; apply continuous_matrix; intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact continuous_const | exact det | exact entry _ _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.matrix_submatrix; apply Continuous.matrix_submatrix
    exact continuous_subtype_val.comp continuous_subtype_val

lemma wall_chart_apply (u : ℝ≥0 × ℝ≥0) (e : Equiv.Perm (Fin 3))
    (h : levels u (e 0) = levels u (e 1)) (k : levels u (e 0) ≠ levels u (e 2)) (U : O₂) :
    (wall_chart u e h k U).val = insertPlane e U := by
  unfold wall_chart
  simp

lemma wall_chart_symm_apply (u : ℝ≥0 × ℝ≥0) (e : Equiv.Perm (Fin 3))
    (h : levels u (e 0) = levels u (e 1)) (k : levels u (e 0) ≠ levels u (e 2))
    (R : MulAction.stabilizer G (sectionMatrix u)) :
    ((wall_chart u e h k).symm R).val = plane (R.val.val.submatrix e e) := by
  unfold wall_chart
  rfl

lemma open_walls {u : ℝ≥0 × ℝ≥0} (h : u.1 = 0 ∧ 0 < u.2 ∨ 0 < u.1 ∧ u.2 = 0) :
    Nonempty (ContinuousMulEquiv O₂ (MulAction.stabilizer G (sectionMatrix u))) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨wall_chart u (Equiv.refl _) (by simp [levels,a]) (by
      simp [levels,a]; linarith [show 0 < (u.2 : ℝ) from b])⟩
  · exact ⟨wall_chart u Fin.revPerm (by simp [levels,b]) (by
      simp [levels,b]; linarith [show 0 < (u.1 : ℝ) from a])⟩

end Topology.TracelessRotation
