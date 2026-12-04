/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Determinants of matrices with homogeneous rows

Adapted from the repository's formalization of Amotz Oppenheim and Mark Shusterman,
*Squarefree polynomials with prescribed coefficients* (2017), arXiv:1707.06528v1.
-/

public section

open scoped BigOperators

namespace Matrix

/-- For a finite square matrix of polynomials over a commutative ring, if every entry in row
`i` is homogeneous of degree `w i`, then the determinant is homogeneous of degree `∑ i, w i`. -/
theorem isHomogeneous_det_of_row {R ι σ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ R)) (w : ι → ℕ)
    (hM : ∀ i j, (M i j).IsHomogeneous (w i)) :
    M.det.IsHomogeneous (∑ i, w i) := by
  classical
  rw [det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro e _
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ M (e i) i)
    (fun i ↦ w (e i)) (fun i _ ↦ hM (e i) i)
  rw [Equiv.sum_comp e w] at hp
  simpa only [map_intCast] using hp.C_mul ((Equiv.Perm.sign e : ℤ) : R)

end Matrix
