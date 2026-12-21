/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.TracelessRotation.Quotient
import Mathlib.Tactic

/-!
# Entrywise tests for all stabilizers in a marked eigenframe
-/

public noncomputable section
open Matrix Set Function Topology NNReal
namespace Topology.TracelessRotation

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "G" => specialOrthogonalGroup (Fin 3) ℝ

lemma block_test (u : ℝ≥0 × ℝ≥0) (Q : G) : Q ∈ MulAction.stabilizer G (sectionMatrix u) ↔
    ∀ i j, levels u i ≠ levels u j → Q.val i j = 0 := by
  rw [mem_stabilizer, ← Matrix.ext_iff]; constructor
  · intro h i j ne; have e := h i j
    change (Q.val * diagonal (levels u)) i j = (diagonal (levels u) * Q.val) i j at e
    rw [mul_diagonal, diagonal_mul] at e
    have zero : Q.val i j * (levels u i - levels u j) = 0 := by linarith
    exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne)
  · intro h i j
    change (Q.val * Matrix.diagonal (levels u)) i j = (Matrix.diagonal (levels u) * Q.val) i j
    rw [mul_diagonal,diagonal_mul]; by_cases eq : levels u i = levels u j
    · rw [eq,mul_comm]
    · simp [h i j eq]

lemma apex : MulAction.stabilizer G (sectionMatrix (0,0)) = ⊤ := by
  apply top_unique; intro Q _; apply (block_test _ _).mpr
  intro i j ne; have z (k : Fin 3) : levels (0,0) k = 0 := by fin_cases k <;> norm_num [levels]
  exact (ne ((z i).trans (z j).symm)).elim

private lemma simple_levels (u : ℝ≥0 × ℝ≥0) (a : 0 < u.1) (b : 0 < u.2) : Injective (levels u) := by
  apply StrictAnti.injective; rw [Fin.strictAnti_iff_succ_lt]; intro i; fin_cases i <;>
    simp [levels] <;> linarith [show 0 < (u.1 : ℝ) from a,show 0 < (u.2 : ℝ) from b]

/-- **Diagonal sign matrix.** The diagonal matrix with entries $a$, $b$ and $ab$. -/
@[expose]
def signs (a b : ℝ) : M := diagonal ![a,b,a*b]

/-- **An interior gap pair has precisely the four determinant-one diagonal signs as stabilizer.**
In an ordered eigenframe for a real symmetric traceless three-by-three matrix with both gaps
positive, the stabilizing rotations are the four diagonal matrices with entries $\pm1$ and
product one.

Source: Computing the isotropy groups is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.10x, printed p. 158.
-/
theorem interior_signs (u : ℝ≥0 × ℝ≥0) (a : 0 < u.1) (b : 0 < u.2) (Q : G) :
    Q ∈ MulAction.stabilizer G (sectionMatrix u) ↔
    Q.val ∈ ({signs 1 1,signs 1 (-1),signs (-1) 1,signs (-1) (-1)} : Set M) := by
  constructor
  · intro mem; let d := Q.val.diag
    have diag : Q.val = diagonal d := by
      ext i j; by_cases eq : i = j
      · subst j; simp [d]
      · rw [diagonal_apply_ne _ eq]; exact (block_test _ _).mp mem i j ((simple_levels u a b).ne eq)
    have sq (i : Fin 3) : d i*d i = 1 := by
      have e := orthoR Q; rw [diag,diagonal_transpose,diagonal_mul_diagonal] at e
      simpa using congrArg (fun A : M => A i i) e
    have det := Q.property.2; change Q.val.det = 1 at det
    rw [diag,det_diagonal,Fin.prod_univ_three] at det
    rw [diag]; have form : d = ![d 0,d 1,d 2] := by funext i; fin_cases i <;> rfl
    rw [form]
    rcases mul_self_eq_one_iff.mp (sq 0) with h|h <;>
      rcases mul_self_eq_one_iff.mp (sq 1) with k|k <;>
      rcases mul_self_eq_one_iff.mp (sq 2) with l|l <;>
      norm_num [h,k,l,signs] at det <;> norm_num [h,k,l,signs]
  · intro h; apply (mem_stabilizer _ _).mpr
    change Q.val * Matrix.diagonal (levels u) = Matrix.diagonal (levels u) * Q.val
    rcases h with h|h|h|h <;> rw [show Q.val = _ from h] <;>
      simp [signs,diagonal_mul_diagonal,mul_comm]

/-- **One oriented eigenframe recovers the complete stabilizer of an arbitrary marked matrix.**
For any real symmetric traceless three-by-three matrix, a proper rotation carries the ordered
diagonal at its gap pair to that matrix. A rotation stabilizes it exactly when, in that same
frame, the entries between different eigenlevels vanish.

Source: Derived here for the isotropy groups posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.10x, printed p. 158.
-/
theorem transported (A : space) : let u := quadrant (Quotient.mk _ A)
    ∃ R : G, R • sectionMatrix u = A ∧ ∀ Q : G, Q ∈ MulAction.stabilizer G A ↔
      ∀ i j, levels u i ≠ levels u j → (R⁻¹*Q*R).val i j = 0 := by
  intro u; obtain ⟨R,e⟩ := (orbit_coordinates A u).mp rfl
  refine ⟨R,e,?_⟩; intro Q; rw [← block_test,← e,MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  rw [Subgroup.mem_map_equiv]; rfl

end Topology.TracelessRotation
