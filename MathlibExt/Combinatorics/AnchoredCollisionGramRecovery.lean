/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Calibrated triple collisions and address identification

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address maps and collisions, pp. 64–67. Vadhan describes hash functions and
address collisions. The two collision tables and the finite recovery argument are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AnchoredCollisionGramRecovery
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Two collision observation tables.** The ordinary Gram entry is the chance
that two independent addresses from the indicated rows agree. Its weighted counterpart is
the chance that an independent address with calibrated bucket probabilities $a$ agrees too.
Both tables include two independent draws from the same row on their diagonals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address maps and collisions, pp. 64–67. Vadhan describes collisions of hash
addresses. This pair of collision observations is defined here. -/
def tables (a : I → ℝ) (P : Matrix I I ℝ) := (P*Pᵀ,P*diagonal a*Pᵀ)

/-- **A calibrated third address identifies every row from collision observations.**
For an invertible square table of address laws, knowing its two collision matrices recovers
the entire table against any competing row-normalized table. The anchor weights must be
distinct, so they name the columns; a competing table need not be assumed invertible. The
algebraic statement also allows signed entries. Ordinary pair collision observations alone
do not suffice, as deterministic binary addresses already demonstrate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address maps and collisions, pp. 64–67. Vadhan considers address collisions
for random tables. The identifiability with a calibrated independent probe and its contrast with
pairs alone are proved here. -/
theorem recover (a : I → ℝ) (distinct : Function.Injective a) (P Q : Matrix I I ℝ)
    (invert : IsUnit P.det) (pr : P *ᵥ 1 = 1) (qr : Q *ᵥ 1 = 1) :
    (tables a P=tables a Q ↔ P=Q) ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,A≠B ∧ A *ᵥ 1=1 ∧ B *ᵥ 1=1 ∧ A*Aᵀ=B*Bᵀ := by
  classical
  refine ⟨⟨?_,fun e ↦ congrArg (tables a) e⟩,?_⟩
  · intro obs; let U := P⁻¹*Q; let D := diagonal a
    have li := nonsing_inv_mul P invert; have ri := mul_nonsing_inv P invert
    have fac : P*U=Q := by dsimp [U]; rw [← mul_assoc,ri,one_mul]
    have clean (X Y : Matrix I I ℝ) (eq : P*X*Pᵀ=P*Y*Pᵀ) : X=Y := by
      have right : Pᵀ*(P⁻¹)ᵀ=1 := by rw [← transpose_mul,li,transpose_one]
      have e := congrArg (fun M : Matrix I I ℝ ↦ P⁻¹*M*(P⁻¹)ᵀ) eq
      simp only [← mul_assoc,li,one_mul] at e; simpa only [mul_assoc,right,mul_one] using e
    have gram := congrArg Prod.fst obs; have tri := congrArg Prod.snd obs
    change P*Pᵀ=Q*Qᵀ at gram; change P*D*Pᵀ=Q*D*Qᵀ at tri
    rw [← fac,transpose_mul] at gram tri
    have ortho : U*Uᵀ=1 := clean _ _ (by simpa only [mul_assoc,mul_one,one_mul] using gram.symm)
    have ortho' := mul_eq_one_comm.mp ortho
    have tagged : U*D*Uᵀ=D := clean _ _ (by simpa only [mul_assoc] using tri.symm)
    have comm : U*D=D*U := by
      have e := congrArg (fun M : Matrix I I ℝ ↦ M*U) tagged
      simpa only [mul_assoc,ortho',mul_one] using e
    have off (i j : I) (ne : i≠j) : U i j=0 := by
      have e := congrArg (fun M : Matrix I I ℝ ↦ M i j) comm
      change (U*diagonal a) i j=(diagonal a*U) i j at e
      rw [mul_diagonal,diagonal_mul] at e
      have z : U i j*(a j-a i)=0 := by linear_combination e
      exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (distinct.ne ne.symm))
    have vec : U *ᵥ 1=1 := by
      have eq : P *ᵥ (U *ᵥ 1)=P *ᵥ 1 := by rw [mulVec_mulVec,fac,pr,qr]
      apply_fun (fun v ↦ P⁻¹ *ᵥ v) at eq
      simpa only [mulVec_mulVec,← mul_assoc,li,one_mul,one_mulVec] using eq
    have diag i : U i i=1 := by
      have e := congrFun vec i; change (∑ j,U i j*1)=1 at e
      simp only [mul_one] at e
      rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ ne ↦ off i j ne.symm)] at e; exact e
    have one : U=1 := by ext i j; by_cases eq : i=j <;> simp [Matrix.one_apply,eq,off,diag]
    rw [← fac,one,mul_one]
  · let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i=j then 0 else 1
    refine ⟨A,B,?_,by simp [A],?_,?_⟩
    · intro h; have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
      norm_num [A,B] at e
    · ext i; fin_cases i <;> norm_num [B,mulVec,dotProduct,Fin.sum_univ_two]
    · ext i j; rw [Matrix.mul_apply,Matrix.mul_apply]
      simp only [Fin.sum_univ_two,transpose_apply]; fin_cases i <;> fin_cases j <;> norm_num [A,B]

end MathlibExt.Combinatorics.AnchoredCollisionGramRecovery
