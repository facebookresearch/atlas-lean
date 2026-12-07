/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Ideal.Quotient.PolynomialSystemSquareZeroObstruction
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Tactic.NormNum

/-!
For the equations `x² - 4` and `x² - 4 + 3ε`, the representatives `2 + ε`
and `2 + 2ε` have different defects. Both have cokernel class represented by
`(0, 3ε)`, detected by the difference between the two rows.
-/

open MvPolynomial
open scoped DualNumber

noncomputable section

namespace PolynomialSystemSquareZeroObstructionTest

private abbrev A := ℤ[ε]
private abbrev J := TrivSqZeroExt.kerIdeal ℤ ℤ
private abbrev Poly := MvPolynomial Unit A

private def offset (j : Bool) : ℤ := if j then 3 else 0
private def eps (z : ℤ) : J :=
  ⟨TrivSqZeroExt.inr z, (TrivSqZeroExt.mem_kerIdeal_iff_inr ℤ ℤ _).2 rfl⟩
private def F (j : Bool) : Poly := X () ^ 2 - C 4 + C (eps (offset j) : A)
private def point (r : ℤ) (_ : Unit) : A := ⟨2, r⟩

private theorem value (r : ℤ) (j : Bool) :
    aeval (point r) (F j) = (eps (4 * r + offset j) : A) := by
  simp only [F, map_add, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [pow_two]
  apply TrivSqZeroExt.ext
  · change (2 : ℤ) * 2 - 4 + 0 = 0
    decide
  · change 2 * r + r * 2 - 0 + offset j = 4 * r + offset j
    omega

private theorem solves (r : ℤ) (j : Bool) : Ideal.Quotient.mk J (aeval (point r) (F j)) = 0 := by
  rw [value, Ideal.Quotient.eq_zero_iff_mem]
  exact (eps _).property

private abbrev jac (r : ℤ) := squareZeroJacobian J F (point r)
private abbrev defect (r : ℤ) := squareZeroDefect J F (point r) (solves r)

private theorem defect_value (r : ℤ) (j : Bool) : defect r j = eps (4 * r + offset j) :=
  Subtype.ext (value r j)

private theorem row (r : ℤ) (d : Unit → J) (j : Bool) :
    jac r d j = eps (4 * (d () : A).snd) := by
  rw [squareZeroJacobian_apply, Fintype.sum_unique]
  have hfst : (d () : A).fst = 0 := by
    have h := (TrivSqZeroExt.mem_kerIdeal_iff_inr ℤ ℤ _).1 (d ()).property
    exact congrArg TrivSqZeroExt.fst h
  apply Subtype.ext
  change aeval (point r) (pderiv () (F j)) * (d () : A) = (eps _ : A)
  have hp : pderiv () (F j) = (2 : Poly) * X () := by
    unfold F
    rw [map_add, map_sub, pderiv_C, pderiv_C, add_zero, sub_zero, pderiv_pow, pderiv_X_self]
    norm_num
  rw [hp, map_mul, aeval_X, show aeval (point r) (2 : Poly) = (2 : A) from map_ofNat _ 2]
  apply TrivSqZeroExt.ext
  · change (2 : ℤ) * 2 * (d () : A).fst = 0
    rw [hfst, mul_zero]
  · change (2 : ℤ) * 2 * (d () : A).snd + (2 * r + 0 * 2) * (d () : A).fst =
      4 * (d () : A).snd
    rw [hfst, mul_zero, add_zero]
    rfl

private def rowDifference : (Bool → J) →ₗ[A] J :=
  (LinearMap.proj true : (Bool → J) →ₗ[A] J) - (LinearMap.proj false : (Bool → J) →ₗ[A] J)

private theorem rowDifference_apply (v : Bool → J) : rowDifference v = v true - v false := by
  exact LinearMap.sub_apply (LinearMap.proj true : (Bool → J) →ₗ[A] J)
    (LinearMap.proj false : (Bool → J) →ₗ[A] J) v

private def read (r : ℤ) : ((Bool → J) ⧸ (jac r).range) →ₗ[A] J :=
  (jac r).range.liftQ rowDifference (by
    rintro _ ⟨d, rfl⟩
    rw [LinearMap.mem_ker, rowDifference_apply, row, row, sub_self])

private theorem read_mkQ (r : ℤ) (v : Bool → J) :
    read r ((jac r).range.mkQ v) = v true - v false := by
  rw [read, Submodule.mkQ_apply, Submodule.liftQ_apply, rowDifference_apply]

private def supplied (j : Bool) : J := eps (offset j)

-- Compute both defects before projecting them to the cokernel.
example : (defect 1 false : A).snd = 4 ∧ (defect 1 true : A).snd = 7 ∧
    (defect 2 false : A).snd = 8 ∧ (defect 2 true : A).snd = 11 := by
  simp only [defect_value]
  decide

private theorem class_of_defect (r s : ℤ) :
    (jac r).range.mkQ (defect s) = (jac r).range.mkQ supplied := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun _ ↦ eps s, ?_⟩
  funext j
  rw [row]
  change eps (4 * s) = defect s j - eps (offset j)
  rw [defect_value]
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · rfl
  · change 4 * s = (4 * s + offset j) - offset j
    omega

example : squareZeroObstruction J F (point 1) (solves 1) = (jac 1).range.mkQ (defect 2) :=
  (class_of_defect 1 1).trans (class_of_defect 1 2).symm

-- Read each native cokernel directly on its own defect, not by transporting a class.
private theorem read_defect (r : ℤ) :
    (read r (squareZeroObstruction J F (point r) (solves r)) : A).snd = 3 := by
  rw [squareZeroObstruction, read_mkQ]
  change ((defect r true - defect r false : J) : A).snd = 3
  rw [defect_value, defect_value]
  change (4 * r + 3) - (4 * r + 0) = 3
  omega

example : (read 1 (squareZeroObstruction J F (point 1) (solves 1)) : A).snd = 3 ∧
    (read 2 (squareZeroObstruction J F (point 2) (solves 2)) : A).snd = 3 :=
  ⟨read_defect 1, read_defect 2⟩

-- The separately specified class `(0, 3ε)` is nonzero in the native quotient.
example : (jac 1).range.mkQ supplied ≠ 0 := by
  intro h
  have hd := congrArg (fun q ↦ (read 1 q : A).snd) h
  rw [read_mkQ, map_zero] at hd
  change (3 : ℤ) = 0 at hd
  exact (by decide : (3 : ℤ) ≠ 0) hd

private theorem same_reduction (i : Unit) :
    Ideal.Quotient.mk J (point 2 i) = Ideal.Quotient.mk J (point 1 i) :=
  Ideal.Quotient.eq.mpr (show (eps 1 : A) ∈ J from (eps 1).property)

example : jac 2 = jac 1 :=
  squareZeroJacobian_eq_of_quotient_eq J (TrivSqZeroExt.kerIdeal_sq ℤ ℤ) F _ _ same_reduction

end PolynomialSystemSquareZeroObstructionTest
