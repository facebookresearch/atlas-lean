/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The upper unitriangular Sylow subgroup

The upper triangular matrices with diagonal entries all equal to `1` form a Sylow
`p`-subgroup of `GL (Fin n) (ZMod p)` for prime `p`. The entries strictly above the
diagonal are free, and their number is the multiplicity of `p` in the ambient order.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01 (2025), Example 5.3, PDF pp. 78–79.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {p n : ℕ}

private lemma mul_apply_diag_of_upperTriangular
    {A B : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i ?_ ?_
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · rw [hA (i := i) (j := k) hki, zero_mul]
    · rw [hB (i := k) (j := i) hik, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private def upperUnitriangularSubmonoid (p n : ℕ) : Submonoid (GL (Fin n) (ZMod p)) where
  carrier := { A | (A : Matrix (Fin n) (Fin n) (ZMod p)).IsUpperTriangular ∧
    ∀ i, (A : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1 }
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) (ZMod p)).IsUpperTriangular ∧
      ∀ i, (1 : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1
    exact ⟨Matrix.blockTriangular_one, fun i => by simp⟩
  mul_mem' := by
    rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
    refine ⟨Matrix.BlockTriangular.mul hA hB, ?_⟩
    intro i
    change ((A : Matrix (Fin n) (Fin n) (ZMod p)) *
      (B : Matrix (Fin n) (Fin n) (ZMod p))) i i = 1
    rw [mul_apply_diag_of_upperTriangular hA hB, dA i, dB i, one_mul]

/-- The subgroup of invertible matrices over `ZMod p` that are upper triangular with every
diagonal entry equal to `1`. -/
def upperUnitriangular (p n : ℕ) [Fact p.Prime] : Subgroup (GL (Fin n) (ZMod p)) :=
  { upperUnitriangularSubmonoid p n with
    inv_mem' := by
      intro A hA
      change A⁻¹ ∈ upperUnitriangularSubmonoid p n
      change A ∈ upperUnitriangularSubmonoid p n at hA
      have hInv : A ^ (orderOf A - 1) = A⁻¹ := by
        calc
          A ^ (orderOf A - 1) = A ^ orderOf A * (A ^ (1 : ℕ))⁻¹ :=
            pow_sub A (orderOf_pos A)
          _ = A⁻¹ := by rw [pow_orderOf_eq_one, pow_one, one_mul]
      rw [← hInv]
      exact pow_mem hA _ }

@[simp]
theorem mem_upperUnitriangular [Fact p.Prime] {A : GL (Fin n) (ZMod p)} :
    A ∈ upperUnitriangular p n ↔
      (A : Matrix (Fin n) (Fin n) (ZMod p)).IsUpperTriangular ∧
      ∀ i, (A : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1 :=
  Iff.rfl

private def strictUpperEntries (A : Matrix (Fin n) (Fin n) (ZMod p))
    (c : Σ j : Fin n, Fin j.val) : ZMod p :=
  A ⟨c.2.val, c.2.isLt.trans c.1.isLt⟩ c.1

private def unitriangularMatrix (x : (Σ j : Fin n, Fin j.val) → ZMod p) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => if h : i < j then x ⟨j, ⟨i.val, h⟩⟩ else if i = j then 1 else 0

private lemma unitriangularMatrix_upper (x : (Σ j : Fin n, Fin j.val) → ZMod p) :
    (unitriangularMatrix x).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [unitriangularMatrix, Matrix.of_apply, dite_eq_right (not_lt_of_gt hij),
    ite_eq_right (ne_of_gt hij)]

private lemma unitriangularMatrix_diag (x : (Σ j : Fin n, Fin j.val) → ZMod p) (i : Fin n) :
    unitriangularMatrix x i i = 1 := by
  simp [unitriangularMatrix]

private def upperUnitriangularFromEntries [Fact p.Prime]
    (x : (Σ j : Fin n, Fin j.val) → ZMod p) : upperUnitriangular p n := by
  have hdet : (unitriangularMatrix x).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (unitriangularMatrix_upper x)]
    simp only [unitriangularMatrix_diag, Finset.prod_const_one]
  refine ⟨mkOfDetNeZero (unitriangularMatrix x) (hdet.symm ▸ one_ne_zero), ?_⟩
  exact mem_upperUnitriangular.mpr ⟨unitriangularMatrix_upper x, unitriangularMatrix_diag x⟩

private def upperUnitriangularEquiv (p n : ℕ) [Fact p.Prime] :
    upperUnitriangular p n ≃ ((Σ j : Fin n, Fin j.val) → ZMod p) where
  toFun A := strictUpperEntries (A.val : Matrix (Fin n) (Fin n) (ZMod p))
  invFun := upperUnitriangularFromEntries
  left_inv A := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change unitriangularMatrix (strictUpperEntries (A.val : Matrix (Fin n) (Fin n) (ZMod p)))
      i j = (A.val : Matrix (Fin n) (Fin n) (ZMod p)) i j
    have hA := mem_upperUnitriangular.mp A.property
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [unitriangularMatrix, Matrix.of_apply, dite_eq_left hij, strictUpperEntries]
    · rw [unitriangularMatrix_diag, hA.2]
    · rw [hA.1 (i := i) (j := j) hji]
      exact unitriangularMatrix_upper _ (i := i) (j := j) hji
  right_inv x := by
    funext c
    rcases c with ⟨j, i⟩
    change unitriangularMatrix x ⟨i.val, i.isLt.trans j.isLt⟩ j = x ⟨j, i⟩
    have hij : (⟨i.val, i.isLt.trans j.isLt⟩ : Fin n) < j := i.isLt
    rw [unitriangularMatrix, Matrix.of_apply, dite_eq_left hij]

private lemma sum_fin_val (n : ℕ) : (∑ i : Fin n, i.val) = n * (n - 1) / 2 := by
  calc
    (∑ i : Fin n, i.val) = ∑ i ∈ Finset.range n, i :=
      (Finset.sum_range (n := n) (fun i : ℕ => i)).symm
    _ = _ := Finset.sum_range_id n

private lemma card_upperUnitriangular (p n : ℕ) [Fact p.Prime] :
    Nat.card (upperUnitriangular p n) = p ^ (n * (n - 1) / 2) := by
  classical
  rw [Nat.card_congr (upperUnitriangularEquiv p n), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_fin_val]

private lemma factorization_pow_sub_pow (hp : p.Prime) {i n : ℕ} (hi : i < n) :
    p ^ n - p ^ i ≠ 0 ∧ (p ^ n - p ^ i).factorization p = i := by
  have hsplit : p ^ n - p ^ i = p ^ i * (p ^ (n - i) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, add_comm i, Nat.sub_add_cancel hi.le]
  have hdvd : p ∣ p ^ (n - i) := by
    have hs : 1 ≤ n - i := Nat.sub_pos_of_lt hi
    rw [← Nat.sub_add_cancel hs, pow_succ']
    exact dvd_mul_right _ _
  have hndvd : ¬ p ∣ p ^ (n - i) - 1 := by
    intro h
    have hpow : 1 ≤ p ^ (n - i) := pow_pos hp.pos _
    apply hp.not_dvd_one
    rwa [Nat.dvd_add_iff_right h, Nat.sub_add_cancel hpow]
  have hne : p ^ (n - i) - 1 ≠ 0 := by
    intro h
    exact hndvd (h.symm ▸ dvd_zero p)
  have hi₀ : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [hsplit]
  refine ⟨mul_ne_zero hi₀ hne, ?_⟩
  rw [Nat.factorization_mul hi₀ hne, Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

private lemma factorization_glOrderProduct (hp : p.Prime) (n : ℕ) :
    (∏ i : Fin n, (p ^ n - p ^ i.val)).factorization p = n * (n - 1) / 2 := by
  have hnonzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), p ^ n - p ^ i.val ≠ 0 :=
    fun i _ => (factorization_pow_sub_pow hp i.isLt).1
  rw [Nat.factorization_prod hnonzero, Finsupp.finsetSum_apply]
  calc
    (∑ i : Fin n, (p ^ n - p ^ i.val).factorization p) = ∑ i : Fin n, i.val :=
      Finset.sum_congr rfl fun i _ => (factorization_pow_sub_pow hp i.isLt).2
    _ = _ := sum_fin_val n

/-- For prime `p` and `1 ≤ n`, the order of `GL (Fin n) (ZMod p)` is the finite-field
product `∏ i : Fin n, (p ^ n - p ^ i.val)`, with `p`-multiplicity `n * (n - 1) / 2`.
The upper unitriangular subgroup has order `p ^ (n * (n - 1) / 2)` and is the
underlying subgroup of a `Sylow p` of this general linear group. -/
theorem upperUnitriangular_sylow (p n : ℕ) [Fact p.Prime] (_hn : 1 ≤ n) :
    Nat.card (GL (Fin n) (ZMod p)) = (∏ i : Fin n, (p ^ n - p ^ i.val)) ∧
      (Nat.card (GL (Fin n) (ZMod p))).factorization p = n * (n - 1) / 2 ∧
      Nat.card (upperUnitriangular p n) = p ^ (n * (n - 1) / 2) ∧
      ∃ P : Sylow p (GL (Fin n) (ZMod p)),
        (P : Subgroup (GL (Fin n) (ZMod p))) = upperUnitriangular p n := by
  have hcard : Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ i.val) := by
    simpa only [ZMod.card] using (Matrix.card_GL_field (𝔽 := ZMod p) n)
  have hmult : (Nat.card (GL (Fin n) (ZMod p))).factorization p = n * (n - 1) / 2 := by
    rw [hcard]
    exact factorization_glOrderProduct Fact.out n
  have hsubgroup := card_upperUnitriangular p n
  have hU : Nat.card (upperUnitriangular p n) =
      p ^ (Nat.card (GL (Fin n) (ZMod p))).factorization p := by
    rw [hmult, hsubgroup]
  exact ⟨hcard, hmult, hsubgroup, Sylow.ofCard _ hU, Sylow.coe_ofCard _ hU⟩

end Matrix.GeneralLinearGroup
