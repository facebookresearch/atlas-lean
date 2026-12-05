/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection

/-!
# Tensor codes and dual tensor codes

On a product of coordinate sets, the tensor code imposes both column and row constraints.
The dual tensor code is instead a *sum*: a word can be split into one column-constrained and
one row-constrained word. In particular it is the dual of the product of the two dual codes,
not in general the dual of the product of the original codes.

## Reference

A. Leverrier and G. Zémor, [*Quantum Tanner codes*, §3.5, p. 15](https://arxiv.org/pdf/2202.13641#page=15).
Their definitions are for binary codes of equal length. The linear identities below also hold
over any field, with distinct finite coordinate sets for the rows and columns.
-/

@[expose] public noncomputable section

namespace Cslib.CodingTheory.LinearCode

open Module Matrix
open scoped BigOperators

variable {F A B : Type*} [Field F]

/-- Words on `A × B` whose column at each `j : B` is a codeword of `C`. -/
def columnCode (C : LinearCode F A) (B : Type*) : LinearCode F (A × B) :=
  ⨅ j : B, C.comap (LinearMap.funLeft F F (fun i : A => (i, j)))

/-- Words on `A × B` whose row at each `i : A` is a codeword of `D`. -/
def rowCode (A : Type*) (D : LinearCode F B) : LinearCode F (A × B) :=
  ⨅ i : A, D.comap (LinearMap.funLeft F F (fun j : B => (i, j)))

theorem mem_columnCode {C : LinearCode F A} {x : A × B → F} :
    x ∈ columnCode C B ↔ ∀ j, (fun i => x (i, j)) ∈ C := by
  simp only [columnCode, Submodule.mem_iInf, Submodule.mem_comap]; rfl

theorem mem_rowCode {D : LinearCode F B} {x : A × B → F} :
    x ∈ rowCode A D ↔ ∀ i, (fun j => x (i, j)) ∈ D := by
  simp only [rowCode, Submodule.mem_iInf, Submodule.mem_comap]; rfl

/-- **Tensor code.** A word lies in `tensorCode C D` precisely when its columns lie in `C`
and its rows in `D`. The indices of a coordinate are ordered (row, column). -/
def tensorCode (C : LinearCode F A) (D : LinearCode F B) : LinearCode F (A × B) :=
  columnCode C B ⊓ rowCode A D

theorem mem_tensorCode {C : LinearCode F A} {D : LinearCode F B} {x : A × B → F} :
    x ∈ tensorCode C D ↔ (∀ j, (fun i => x (i, j)) ∈ C) ∧ (∀ i, (fun j => x (i, j)) ∈ D) :=
  and_congr mem_columnCode mem_rowCode

/-- **Dual tensor code.** A sum of two words, one satisfying all column constraints and the
other satisfying all row constraints. Neither summand need satisfy the other constraints. -/
def dualTensorCode (C : LinearCode F A) (D : LinearCode F B) : LinearCode F (A × B) :=
  columnCode C B ⊔ rowCode A D

theorem mem_dualTensorCode {C : LinearCode F A} {D : LinearCode F B} {x : A × B → F} :
    x ∈ dualTensorCode C D ↔ ∃ u v : A × B → F, (∀ j, (fun i => u (i, j)) ∈ C) ∧
        (∀ i, (fun j => v (i, j)) ∈ D) ∧ u + v = x := by
  rw [dualTensorCode, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    exact ⟨u, v, mem_columnCode.mp hu, mem_rowCode.mp hv, h⟩
  · rintro ⟨u, v, hu, hv, h⟩
    exact ⟨u, mem_columnCode.mpr hu, v, mem_rowCode.mpr hv, h⟩

@[simp] theorem tensorCode_top (C : LinearCode F A) :
    tensorCode C (⊤ : LinearCode F B) = columnCode C B := by
  ext x
  simp [mem_tensorCode, mem_columnCode]

@[simp] theorem top_tensorCode (D : LinearCode F B) :
    tensorCode (⊤ : LinearCode F A) D = rowCode A D := by
  ext x
  simp [mem_tensorCode, mem_rowCode]

/-- In the sum description the unconstrained factor is the entire coordinate space. -/
theorem dualTensorCode_eq_sup (C : LinearCode F A) (D : LinearCode F B) :
    dualTensorCode C D = tensorCode C (⊤ : LinearCode F B) ⊔ tensorCode (⊤ : LinearCode F A) D := by
  simp [dualTensorCode]

section Duality

variable [Fintype A] [Fintype B]

/-- Testing a word against column-only and row-only words recovers the two local dual codes. -/
theorem dual_dualTensorCode (C : LinearCode F A) (D : LinearCode F B) :
    (dualTensorCode C D).dual = tensorCode C.dual D.dual := by
  classical
  ext x
  rw [mem_dual, mem_tensorCode]
  constructor
  · intro h
    constructor
    · intro j
      apply mem_dual.mpr
      intro c hc
      let y : A × B → F := fun p => if p.2 = j then c p.1 else 0
      have hy : y ∈ columnCode C B := by
        apply mem_columnCode.mpr
        intro j'
        by_cases hj : j' = j
        · simpa [y, hj] using hc
        · have hz : (fun i => y (i, j')) = (0 : A → F) := by
            funext i; simp [y, hj]
          rw [hz]; exact C.zero_mem
      have := h y ((show columnCode C B ≤ dualTensorCode C D from le_sup_left) hy)
      simpa [dotProduct, Fintype.sum_prod_type, y, mul_ite] using this
    · intro i
      apply mem_dual.mpr
      intro c hc
      let y : A × B → F := fun p => if p.1 = i then c p.2 else 0
      have hy : y ∈ rowCode A D := by
        apply mem_rowCode.mpr
        intro i'
        by_cases hi : i' = i
        · simpa [y, hi] using hc
        · have hz : (fun j => y (i', j)) = (0 : B → F) := by
            funext j; simp [y, hi]
          rw [hz]; exact D.zero_mem
      have := h y ((show rowCode A D ≤ dualTensorCode C D from le_sup_right) hy)
      simpa [dotProduct, Fintype.sum_prod_type_right, y, mul_ite] using this
  · rintro ⟨hc, hr⟩ y hy
    obtain ⟨u, v, hu, hv, rfl⟩ := mem_dualTensorCode.mp hy
    rw [dotProduct_add]
    have hcol : x ⬝ᵥ u = 0 := by
      rw [dotProduct, Fintype.sum_prod_type_right]
      exact Finset.sum_eq_zero fun j _ => mem_dual.mp (hc j) _ (hu j)
    have hrow : x ⬝ᵥ v = 0 := by
      rw [dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun i _ => mem_dual.mp (hr i) _ (hv i)
    rw [hcol, hrow, add_zero]

/-- **Duality identity.** The sum code is the orthogonal complement of the product of the
component duals, under the dot product on the product coordinate set. -/
theorem dualTensorCode_eq_dual (C : LinearCode F A) (D : LinearCode F B) :
    dualTensorCode C D = (tensorCode C.dual D.dual).dual := by
  rw [← dual_dualTensorCode, dual_dual]

end Duality

/-- Applying a linear functional to each column takes a linear combination of the rows. -/
private theorem apply_columns_mem {I : Type*} [Finite I] {D : LinearCode F B}
    (f : (I → F) →ₗ[F] F) (v : I → B → F) (hv : ∀ i, v i ∈ D) :
    (fun j => f (fun i => v i j)) ∈ D := by
  classical
  let _ := Fintype.ofFinite I
  let b := Pi.basisFun F I
  have expand (j : B) : (fun i => v i j) = ∑ i, v i j • b i := by
    simpa only [b, Pi.basisFun_repr] using (b.sum_repr (fun i => v i j)).symm
  have he : (fun j => f (fun i => v i j)) = ∑ i, f (b i) • v i := by
    funext j
    rw [expand j, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [he]
  exact D.sum_mem fun i _ => D.smul_mem _ (hv i)

section Dimension

variable {I : Type*} [Finite I] {C : LinearCode F A} (D : LinearCode F B)

/-- Interpret an array of coefficient rows in the basis `b` of the column code. -/
private def encodeColumns (b : Basis I F C) : (I → D) →ₗ[F] tensorCode C D where
  toFun t := ⟨fun p => (b.equivFun.symm (fun k => (t k).val p.2)).val p.1, mem_tensorCode.mpr ⟨
    fun j => (b.equivFun.symm (fun k => (t k).val j)).property,
    fun i => apply_columns_mem
      ((LinearMap.proj i).comp (C.subtype.comp b.equivFun.symm.toLinearMap))
      (fun k => (t k).val) (fun k => (t k).property)⟩⟩
  map_add' t u := by
    apply Subtype.ext
    funext ⟨i, j⟩
    exact congrArg (fun x : C => x.val i)
      (map_add b.equivFun.symm (fun k => (t k).val j) (fun k => (u k).val j))
  map_smul' a t := by
    apply Subtype.ext
    funext ⟨i, j⟩
    exact congrArg (fun x : C => x.val i) (map_smul b.equivFun.symm a (fun k => (t k).val j))

private theorem encodeColumns_bijective [Finite A] (b : Basis I F C) :
    Function.Bijective (encodeColumns D b) := by
  constructor
  · intro t u he
    funext k
    apply Subtype.ext
    funext j
    have hc : b.equivFun.symm (fun l => (t l).val j) = b.equivFun.symm (fun l => (u l).val j) :=
      Subtype.ext (funext fun i => congrArg (fun x : tensorCode C D => x.val (i, j)) he)
    exact congrFun (b.equivFun.symm.injective hc) k
  · intro x
    obtain ⟨hc, hr⟩ := mem_tensorCode.mp x.property
    let col (j : B) : C := ⟨fun i => x.val (i, j), hc j⟩
    let coord (k : I) : (A → F) →ₗ[F] F :=
      (LinearMap.proj k).comp (b.equivFun.toLinearMap.comp C.subtype.leftInverse)
    have coord_col (k : I) (j : B) : coord k (fun i => x.val (i, j)) = b.equivFun (col j) k := by
      change b.equivFun (C.subtype.leftInverse (C.subtype (col j))) k = _
      rw [LinearMap.leftInverse_apply_of_inj C.ker_subtype]
    have hm (k : I) : (fun j => b.equivFun (col j) k) ∈ D := by
      simp_rw [← coord_col]
      exact apply_columns_mem (coord k) (fun i j => x.val (i, j)) hr
    refine ⟨fun k => ⟨_, hm k⟩, ?_⟩
    apply Subtype.ext
    funext ⟨i, j⟩
    exact congrArg (fun y : C => y.val i) (b.equivFun.symm_apply_apply (col j))

end Dimension

/-- **Dimension of a tensor code.** In a basis of the column code, the coefficient rows
are independently arbitrary words of the row code, so the two component dimensions multiply. -/
theorem finrank_tensorCode [Finite A] [Finite B] (C : LinearCode F A) (D : LinearCode F B) :
    finrank F (tensorCode C D) = finrank F C * finrank F D := by
  classical
  let b := Module.finBasis F C
  let e := LinearEquiv.ofBijective (encodeColumns D b) (encodeColumns_bijective D b)
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  simp

end Cslib.CodingTheory.LinearCode
