/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.DirectSum.Module
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Semisimple

/-!
# Simultaneous diagonalization of commuting diagonalizable operators

A family of diagonalizable operators on a finite-dimensional vector space has diagonal matrices
with respect to one common basis if and only if its members commute pairwise. S. Axler,
*Linear Algebra Done Right*, 4th ed., Springer (2024), proves this over $\mathbf{R}$ or
$\mathbf{C}$ for two operators (5.76); the case of an arbitrary, possibly infinite, set of
diagonalizable operators is posed as an exercise in Section 5E (Exercise 2). The statements
are proved here over any field.

Here an operator $T$ on $V$ is diagonalizable when its matrix with respect to some basis
$b_1, \dots, b_n$ of $V$ is diagonal, where $n = \dim V$ (Axler, 5.50).

## Main results

* `Module.End.exists_basis_forall_isDiag_toMatrix_iff_forall_commute`: a family of diagonalizable
  operators is simultaneously diagonalizable if and only if its members commute pairwise.
* `Module.End.exists_basis_isDiag_toMatrix_and_iff_commute`: the case of two operators.
-/

@[expose] public section

namespace Module.End

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Basis

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- If $f$ maps every vector of a basis $b$ to a multiple of itself, the matrix of $f$ with
respect to $b$ is diagonal. -/
private theorem isDiag_toMatrix_of_forall_apply_eq_smul (b : Module.Basis κ K V)
    (f : Module.End K V) (h : ∀ j, ∃ c : K, f (b j) = c • b j) :
    (LinearMap.toMatrix b b f).IsDiag := by
  intro i j hij
  obtain ⟨c, hc⟩ := h j
  rw [LinearMap.toMatrix_apply, hc, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne hij, smul_zero]

/-- If the matrix of $f$ with respect to a basis $b$ is diagonal, each $b_j$ is mapped by $f$ to
the multiple of itself by the $j$-th diagonal entry. -/
private theorem apply_eq_smul_of_isDiag_toMatrix (b : Module.Basis κ K V) (f : Module.End K V)
    (h : (LinearMap.toMatrix b b f).IsDiag) (j : κ) :
    f (b j) = LinearMap.toMatrix b b f j j • b j := by
  refine b.ext_elem fun i ↦ ?_
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Finsupp.single_eq_same, mul_one, LinearMap.toMatrix_apply]
  · rw [Finsupp.single_eq_of_ne hij, mul_zero, ← LinearMap.toMatrix_apply]
    exact h hij

/-- An operator with a diagonal matrix is the sum of its eigenspaces. -/
private theorem iSup_eigenspace_eq_top_of_isDiag_toMatrix (b : Module.Basis κ K V)
    (f : Module.End K V) (h : (LinearMap.toMatrix b b f).IsDiag) :
    ⨆ μ : K, f.eigenspace μ = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.mem_iSup_of_mem (LinearMap.toMatrix b b f j j) ?_
  exact mem_eigenspace_iff.mpr (apply_eq_smul_of_isDiag_toMatrix b f h j)

/-- An operator with a diagonal matrix is semisimple: it is killed by the squarefree polynomial
$\prod_\mu (X - \mu)$, the product over the distinct diagonal entries. -/
private theorem isSemisimple_of_isDiag_toMatrix (b : Module.Basis κ K V) (f : Module.End K V)
    (h : (LinearMap.toMatrix b b f).IsDiag) : f.IsSemisimple := by
  classical
  set d : κ → K := fun j ↦ LinearMap.toMatrix b b f j j
  set s : Finset K := Finset.univ.image d
  apply isSemisimple_of_squarefree_aeval_eq_zero (p := ∏ μ ∈ s, (X - C μ))
  · exact (separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h).squarefree
  · refine b.ext fun j ↦ ?_
    have hj : d j ∈ s := Finset.mem_image_of_mem d (Finset.mem_univ j)
    rw [← Finset.prod_erase_mul s _ hj, map_mul, mul_apply_eq_comp, aeval_sub, aeval_X,
      aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
      apply_eq_smul_of_isDiag_toMatrix b f h j, sub_self, map_zero, LinearMap.zero_apply]

/-- Operators with diagonal matrices in one common basis commute. -/
private theorem commute_of_isDiag_toMatrix (b : Module.Basis κ K V) {S T : Module.End K V}
    (hS : (LinearMap.toMatrix b b S).IsDiag) (hT : (LinearMap.toMatrix b b T).IsDiag) :
    Commute S T := by
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [map_mul, map_mul]
  change LinearMap.toMatrix b b S * LinearMap.toMatrix b b T =
    LinearMap.toMatrix b b T * LinearMap.toMatrix b b S
  rw [← hS.diagonal_diag, ← hT.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

end Basis

variable [FiniteDimensional K V]

/-- A pairwise commuting family of operators with diagonal matrices (each in its own basis) has
diagonal matrices in one common basis. -/
private theorem exists_basis_forall_isDiag_toMatrix_of_forall_commute {ι : Type*}
    (T : ι → Module.End K V)
    (hT : ∀ i, ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      (LinearMap.toMatrix b b (T i)).IsDiag)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ i, (LinearMap.toMatrix b b (T i)).IsDiag := by
  classical
  have hss : ∀ i, (T i).IsSemisimple := fun i ↦
    (hT i).elim fun b hb ↦ isSemisimple_of_isDiag_toMatrix b (T i) hb
  have hmax : ∀ i μ, (T i).maxGenEigenspace μ = (T i).eigenspace μ := fun i μ ↦
    (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  let W : (ι → K) → Submodule K V := fun χ ↦ ⨅ i, (T i).eigenspace (χ i)
  have hW : W = fun χ ↦ ⨅ i, (T i).maxGenEigenspace (χ i) := by
    funext χ
    simp only [W, hmax]
  have hindep : iSupIndep W := by
    rw [hW]
    exact independent_iInf_maxGenEigenspace_of_forall_mapsTo T
      fun i j φ ↦ mapsTo_maxGenEigenspace_of_comm (hc j i) φ
  have htop : iSup W = ⊤ := by
    rw [hW]
    refine iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute T
      (fun i j _ ↦ hc i j) fun i ↦ ?_
    simp only [hmax]
    obtain ⟨b, hb⟩ := hT i
    exact iSup_eigenspace_eq_top_of_isDiag_toMatrix b (T i) hb
  have hint : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop
  let v : ∀ χ, Module.Basis (Module.Free.ChooseBasisIndex K (W χ)) K (W χ) := fun χ ↦
    Module.Free.chooseBasis K (W χ)
  let B := hint.collectedBasis v
  have : Finite (Σ χ, Module.Free.ChooseBasisIndex K (W χ)) := Module.Finite.finite_basis B
  let _ : Fintype (Σ χ, Module.Free.ChooseBasisIndex K (W χ)) := Fintype.ofFinite _
  let e : (Σ χ, Module.Free.ChooseBasisIndex K (W χ)) ≃ Fin (Module.finrank K V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B).symm
  refine ⟨B.reindex e, fun i ↦ isDiag_toMatrix_of_forall_apply_eq_smul _ _ fun k ↦ ?_⟩
  refine ⟨(e.symm k).1 i, ?_⟩
  have hmem : B (e.symm k) ∈ W (e.symm k).1 := hint.collectedBasis_mem v (e.symm k)
  rw [Module.Basis.reindex_apply]
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hmem i)

/--
**Commuting diagonalizable operators are simultaneously diagonalizable.** Let $V$ be a
finite-dimensional vector space of dimension $n$ over a field $K$, and let $(T_i)_{i \in I}$ be a
family of operators on $V$, indexed by an arbitrary set $I$, each of which is diagonalizable: for
each $i$ there is a basis $b_1, \dots, b_n$ of $V$ with respect to which the matrix of $T_i$ is
diagonal. Then there is a single basis of $V$ with respect to which the matrix of every $T_i$ is
diagonal if and only if $T_i T_j = T_j T_i$ for all $i, j \in I$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), posed as an exercise
in Section 5E (Exercise 2, p. 179) for a set, possibly infinite, of diagonalizable operators on
a finite-dimensional vector space over $\mathbf{R}$ or $\mathbf{C}$; the case of two operators
is 5.76, p. 176, and diagonalizability is definition 5.50, p. 163. The statement over an
arbitrary field is derived here.
-/
theorem exists_basis_forall_isDiag_toMatrix_iff_forall_commute {ι : Type*}
    (T : ι → Module.End K V)
    (hT : ∀ i, ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      (LinearMap.toMatrix b b (T i)).IsDiag) :
    (∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ i, (LinearMap.toMatrix b b (T i)).IsDiag) ↔ ∀ i j, Commute (T i) (T j) := by
  refine ⟨fun ⟨b, hb⟩ i j ↦ commute_of_isDiag_toMatrix b (hb i) (hb j), fun hc ↦ ?_⟩
  exact exists_basis_forall_isDiag_toMatrix_of_forall_commute T hT hc

/--
**Two diagonalizable operators are simultaneously diagonalizable if and only if they commute.**
Let $V$ be a finite-dimensional vector space of dimension $n$ over a field $K$, and let $S$ and
$T$ be operators on $V$, each of which has a diagonal matrix with respect to some basis
$b_1, \dots, b_n$ of $V$. Then there is one basis of $V$ with respect to which both $S$ and $T$
have diagonal matrices if and only if $ST = TS$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), 5.76, p. 176, for
vector spaces over $\mathbf{R}$ or $\mathbf{C}$; diagonalizability is definition 5.50, p. 163.
The statement over an arbitrary field is derived here.
-/
theorem exists_basis_isDiag_toMatrix_and_iff_commute (S T : Module.End K V)
    (hS : ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      (LinearMap.toMatrix b b S).IsDiag)
    (hT : ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      (LinearMap.toMatrix b b T).IsDiag) :
    (∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      (LinearMap.toMatrix b b S).IsDiag ∧ (LinearMap.toMatrix b b T).IsDiag) ↔
      Commute S T := by
  have key := exists_basis_forall_isDiag_toMatrix_iff_forall_commute ![S, T]
    (Fin.forall_fin_two.mpr ⟨hS, hT⟩)
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Commute.refl, true_and, and_true] at key
  rw [key]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

end Module.End
