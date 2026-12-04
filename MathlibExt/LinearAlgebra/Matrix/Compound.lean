/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Compound matrices and the Cauchy–Binet formula

The degree-`k` compound matrix records the `k × k` minors with rows and columns taken in
increasing order. The individual minors are defined for arbitrary linearly ordered index types;
the exterior-power interpretation below, which represents the induced map on the `k`th exterior
power, requires the additional finite-index hypotheses stated there.

The exterior-power proof is adapted from the repository's formalization of Kamio, Koizumi, and Nakazawa,
*Quadratic residues and domino tilings* (2023), <https://arxiv.org/abs/2311.13597>.
-/

namespace Matrix

@[expose] public section

open Set.powersetCard

/-- The degree-`k` compound of `A`, indexed by the `k`-element subsets of its row and
column types. The entry at `s, t` is the determinant with rows `s` and columns `t` in
increasing order. -/
noncomputable def compound {R ι κ : Type*} [CommRing R] [LinearOrder ι] [LinearOrder κ]
    (k : ℕ) (A : Matrix ι κ R) :
    Matrix (Set.powersetCard ι k) (Set.powersetCard κ k) R :=
  fun s t ↦ (A.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det

/-- The entries of a compound matrix are the corresponding ordered minors. -/
theorem compound_apply {R ι κ : Type*} [CommRing R] [LinearOrder ι] [LinearOrder κ]
    {k : ℕ} (A : Matrix ι κ R)
    (s : Set.powersetCard ι k) (t : Set.powersetCard κ k) :
    compound k A s t = (A.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det :=
  rfl

/-- The compound matrix is the matrix of the induced exterior-power map in the
exterior powers of the standard column and row bases. -/
theorem compound_eq_toMatrix {R ι κ : Type*} [CommRing R] [LinearOrder ι] [LinearOrder κ]
    [Finite ι] [Fintype κ] (k : ℕ) (A : Matrix ι κ R) :
    compound k A =
      LinearMap.toMatrix ((Pi.basisFun R κ).exteriorPower k)
        ((Pi.basisFun R ι).exteriorPower k) (exteriorPower.map k (Matrix.toLin' A)) := by
  ext s t
  rw [compound_apply, LinearMap.toMatrix_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti, ← det_transpose]
  congr 1
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_apply]

/-- The compound of a matrix product is the product of the compounds in the same order.
Entrywise, this is the Cauchy–Binet identity for minors. -/
theorem compound_mul {R ι κ ν : Type*} [CommRing R]
    [LinearOrder ι] [LinearOrder κ] [LinearOrder ν]
    [Finite ι] [Fintype κ] [Finite ν] (k : ℕ)
    (A : Matrix ι κ R) (B : Matrix κ ν R) :
    compound k (A * B) = compound k A * compound k B := by
  let _ := Fintype.ofFinite ν
  simp only [compound_eq_toMatrix]
  rw [Matrix.toLin'_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ ((Pi.basisFun R κ).exteriorPower k) _ _ _

/-- The compound of an identity matrix is an identity matrix. -/
@[simp]
theorem compound_one {R ι : Type*} [CommRing R] [LinearOrder ι] [Finite ι] (k : ℕ) :
    compound k (1 : Matrix ι ι R) = 1 := by
  let _ := Fintype.ofFinite ι
  rw [compound_eq_toMatrix, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- Every entry in a degree-zero compound is the empty determinant, which is one. -/
@[simp]
theorem compound_zero_apply {R ι κ : Type*} [CommRing R] [LinearOrder ι] [LinearOrder κ]
    (A : Matrix ι κ R)
    (s : Set.powersetCard ι 0) (t : Set.powersetCard κ 0) :
    compound 0 A s t = 1 := by
  rw [compound_apply, det_isEmpty]

private theorem singletonEmbedding_apply {ι : Type*} [LinearOrder ι] (i : ι) :
    ofFinEmbEquiv.symm (ofSingleton i) 0 = i := by
  have hi : ofFinEmbEquiv.symm (ofSingleton i) 0 ∈ ofSingleton i :=
    (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨0, rfl⟩
  exact Finset.mem_singleton.mp hi

/-- The entry of the degree-one compound at two singletons is the corresponding
entry of the original matrix. -/
@[simp]
theorem compound_singleton_apply {R ι κ : Type*} [CommRing R] [LinearOrder ι] [LinearOrder κ]
    (A : Matrix ι κ R) (i : ι) (j : κ) :
    compound 1 A (ofSingleton i) (ofSingleton j) = A i j := by
  simp only [compound_apply, det_fin_one, submatrix_apply, singletonEmbedding_apply]

/-- At the full row and column sets of a square `Fin n` matrix, the degree-`n`
compound entry is its determinant. -/
theorem compound_top_apply {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    compound n A (ofFinEmbEquiv (OrderEmbedding.id (Fin n)))
      (ofFinEmbEquiv (OrderEmbedding.id (Fin n))) = A.det := by
  rw [compound_apply, Equiv.symm_apply_apply, OrderEmbedding.coe_id, submatrix_id_id]

/-- The determinant of a rectangular product with `n` rows in the left factor is
the sum, over its `n`-element column subsets, of the products of the corresponding
`n × n` minors. -/
theorem det_mul_eq_sum_minors {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (A * B).det = ∑ s : Set.powersetCard (Fin m) n,
      (A.submatrix id (ofFinEmbEquiv.symm s)).det *
        (B.submatrix (ofFinEmbEquiv.symm s) id).det := by
  let full := ofFinEmbEquiv (OrderEmbedding.id (Fin n))
  calc
    (A * B).det = compound n (A * B) full full := (compound_top_apply _).symm
    _ = _ := by
      rw [compound_mul, Matrix.mul_apply]
      simp only [compound_apply, full, Equiv.symm_apply_apply, OrderEmbedding.coe_id]

/-- For a real `n × m` matrix, `det (A * A.transpose)` is the sum of squares of the
`n × n` minors selected by `n`-element column subsets. When `n > m` the sum is
empty and the determinant is zero. This is the real Gram identity used in the upstream formalization of
Richard Kenyon's *Tiling a rectangle with the fewest squares* (1994),
<https://arxiv.org/abs/math/9411215>. -/
theorem gram_det_eq_sum_minors {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (A * A.transpose).det = ∑ s : Set.powersetCard (Fin m) n,
      (A.submatrix id (ofFinEmbEquiv.symm s)).det ^ 2 := by
  rw [det_mul_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro s _
  change _ * ((A.submatrix id (ofFinEmbEquiv.symm s)).transpose).det = _
  rw [det_transpose, pow_two]

end

end Matrix
