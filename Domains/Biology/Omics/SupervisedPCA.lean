/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.SupervisedPCA
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Interval.Finset.Fin

/-!
# Supervised principal component analysis by HSIC maximization

For real feature-by-cell data `X`, a symmetric response kernel `L`, and the centering
matrix `H`, the feature matrix `Q = X H L H Xᵀ` is symmetric, and the projected
linear-kernel HSIC score of a frame `U` with `Uᵀ U = I_d` equals `tr(Uᵀ Q U) / (n - 1)²`.
Given a full orthonormal eigenbasis with antitone eigenvalues, the maximum of
`tr(Uᵀ Q U)` over `Uᵀ U = I_d` is the sum of the first `d` eigenvalues, attained by
the leading frame; when `0 < d < p`, a strict cutoff gap
`eigenvalues d < eigenvalues (d - 1)` makes every optimizer a right orthogonal
rotation of that frame. If `L` is positive semidefinite, so is `Q`, with nonnegative
eigenvalues. Throughout, `1 < n` keeps the HSIC normalization nonzero and `d ≤ p`
permits the orthonormal projection.

Sources: Y. Hao et al., "Integrated analysis of multimodal single-cell data",
Cell 184 (2021), 3573–3587, STAR Methods, "Supervised principal component analysis
for multimodal data", https://doi.org/10.1016/j.cell.2021.04.048;
E. Barshan, A. Ghodsi, Z. Azimifar and M. Zolghadri Jahromi, "Supervised principal
component analysis: visualization, classification and regression on subspaces
and submanifolds", Pattern Recognition 44 (2011), 1357–1371,
https://doi.org/10.1016/j.patcog.2010.12.015.
-/

@[expose] public section

namespace Domains.Biology.SupervisedPCA

open Matrix Matrix.SupervisedPCA

-- An orthogonal diagonalization determines the characteristic polynomial.
private theorem charpoly_eq_prod_X_sub_C {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (e : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (hV : Vᵀ * V = 1)
    (heigen : Q * V = V * diagonal e) :
    Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
  have hdet : IsUnit V.det := by
    have hdet1 := congrArg Matrix.det hV
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet1
    exact IsUnit.of_mul_eq_one _ hdet1
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det V).mpr hdet
  subst hu
  have h2 : ((u⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) : Matrix (Fin p) (Fin p) ℝ) *
      (u : Matrix (Fin p) (Fin p) ℝ) = 1 := Units.inv_mul u
  have hQ : Q = (u : Matrix (Fin p) (Fin p) ℝ) *
      (diagonal e * ((u⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) : Matrix (Fin p) (Fin p) ℝ)) := by
    calc Q = Q * ((u : Matrix (Fin p) (Fin p) ℝ) *
            ((u⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) : Matrix (Fin p) (Fin p) ℝ)) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, heigen, Matrix.mul_assoc]
  rw [hQ, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one,
    Matrix.charpoly_diagonal]

-- Antitone enumerations of one multiset agree, by uniqueness of sorted lists.
private theorem antitone_eq_of_map_eq {p : ℕ} {e s : Fin p → ℝ} (he : Antitone e)
    (hs : Antitone s) (h : Finset.univ.val.map e = Finset.univ.val.map s) : e = s := by
  have hperm : (List.ofFn e).Perm (List.ofFn s) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map e, ← Fin.univ_val_map s]
    exact h
  have hlist : List.ofFn e = List.ofFn s :=
    List.Perm.eq_of_sortedGE he.sortedGE_ofFn hs.sortedGE_ofFn hperm
  exact List.ofFn_injective hlist

-- The given antitone eigenvalues are the canonical symmetric ones.
private theorem eigenvalues_eq_spec {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQ : Q.IsHermitian) (e : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (he : Antitone e)
    (hV : Vᵀ * V = 1) (heigen : Q * V = V * diagonal e) :
    e = LinearMap.IsSymmetric.eigenvalues (isSymmetric_toEuclideanLin_iff.mpr hQ)
      finrank_euclideanSpace_fin := by
  have hchar_e := charpoly_eq_prod_X_sub_C Q e V hV heigen
  have hLForth := Matrix.IsHermitian.leadingFrame_orthonormal hQ (le_refl p)
  have hLFmul : Q * Matrix.IsHermitian.leadingFrame hQ (le_refl p) =
      Matrix.IsHermitian.leadingFrame hQ (le_refl p) *
        diagonal (LinearMap.IsSymmetric.eigenvalues (isSymmetric_toEuclideanLin_iff.mpr hQ)
          finrank_euclideanSpace_fin) := by
    have hmul := Matrix.IsHermitian.mul_leadingFrame hQ (le_refl p)
    have hcast : ∀ j : Fin p, j.castLE (le_refl p) = j := fun j ↦ Fin.ext rfl
    simpa only [hcast] using hmul
  have hchar_s := charpoly_eq_prod_X_sub_C Q _ _ hLForth hLFmul
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (e i))) =
      ∏ i, (Polynomial.X - Polynomial.C (LinearMap.IsSymmetric.eigenvalues
        (isSymmetric_toEuclideanLin_iff.mpr hQ) finrank_euclideanSpace_fin i)) :=
    hchar_e.symm.trans hchar_s
  have hroots := congrArg Polynomial.roots hprod
  have hfun_e : (fun i => Polynomial.X - Polynomial.C (e i)) =
      (fun a => Polynomial.X - Polynomial.C a) ∘ e := rfl
  have hfun_s : (fun i => Polynomial.X - Polynomial.C (LinearMap.IsSymmetric.eigenvalues
        (isSymmetric_toEuclideanLin_iff.mpr hQ) finrank_euclideanSpace_fin i)) =
      (fun a => Polynomial.X - Polynomial.C a) ∘ LinearMap.IsSymmetric.eigenvalues
        (isSymmetric_toEuclideanLin_iff.mpr hQ) finrank_euclideanSpace_fin := rfl
  rw [Finset.prod_eq_multiset_prod, hfun_e, ← Multiset.map_map,
    Polynomial.roots_multiset_prod_X_sub_C, Finset.prod_eq_multiset_prod, hfun_s,
    ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  exact antitone_eq_of_map_eq he
    ((isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues_antitone finrank_euclideanSpace_fin)
    hroots

set_option linter.unusedVariables false in
/-- Supervised principal component analysis maximizes the projected linear-kernel HSIC.
For real feature-by-cell data `X`, symmetric response kernel `L`, and centering matrix
`H = I - (1 / n) e eᵀ`, the feature matrix is `Q = X H L H Xᵀ` and the projected
kernel is `K = (Uᵀ X)ᵀ (Uᵀ X)`. The score equals `tr(Uᵀ Q U) / (n - 1)²`.
Given a full orthonormal eigenbasis `V` with eigenvalues `eigenvalues` in nonincreasing order,
the maximum of `tr(Uᵀ Q U)` over `Uᵀ U = I_d` is the sum of the first `d` eigenvalues,
attained by the first `d` columns of `V`. A strict cutoff gap makes every optimizer
a right orthogonal rotation of that frame. If `L` is positive semidefinite, so is `Q`,
and every eigenvalue is nonnegative.

The sample-size condition `1 < n` makes the empirical HSIC normalization nonzero;
`d ≤ p` permits an orthonormal projection, including `d = p` and the empty frame.
Eigenvalues are indexed from zero, so the cutoff gap is `eigenvalues (d - 1) > eigenvalues d` and is
asserted only when `0 < d < p`. Subtraction in the normalization is over the reals.

Sources: Y. Hao et al., "Integrated analysis of multimodal single-cell data",
Cell 184 (2021), 3573–3587, STAR Methods, "Supervised principal component analysis
for multimodal data", https://doi.org/10.1016/j.cell.2021.04.048;
E. Barshan, A. Ghodsi, Z. Azimifar and M. Zolghadri Jahromi, "Supervised principal
component analysis: visualization, classification and regression on subspaces
and submanifolds", Pattern Recognition 44 (2011), 1357–1371,
https://doi.org/10.1016/j.patcog.2010.12.015. -/
public theorem hsic_maximization (n p d : ℕ) (hn : 1 < n) (hd : d ≤ p)
    (X : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsSymm) (eigenvalues : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (horder : Antitone eigenvalues) (hV : Vᵀ * V = 1)
    (heigen : featureMatrix X L * V = V * diagonal eigenvalues) :
    let Q := featureMatrix X L
    let Ustar := V.submatrix id (Fin.castLE hd)
    Q.IsSymm ∧
    (∀ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 →
      hsic (linearKernel X U) L = (Uᵀ * Q * U).trace / ((n : ℝ) - 1) ^ 2) ∧
    (∀ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 →
      (Uᵀ * Q * U).trace ≤ ∑ j : Fin d, eigenvalues (j.castLE hd)) ∧
    (Ustarᵀ * Ustar = 1 ∧
      (Ustarᵀ * Q * Ustar).trace = ∑ j : Fin d, eigenvalues (j.castLE hd)) ∧
    (∀ (hd₀ : 0 < d) (hdp : d < p),
      eigenvalues ⟨d, hdp⟩ < eigenvalues ⟨d - 1, Nat.lt_of_le_of_lt (Nat.sub_le d 1) hdp⟩ →
      ∀ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 →
        (Uᵀ * Q * U).trace = (∑ j : Fin d, eigenvalues (j.castLE hd)) →
        ∃ R : orthogonalGroup (Fin d) ℝ, U = Ustar * R.val) ∧
    (L.PosSemidef → Q.PosSemidef ∧ ∀ j : Fin p, 0 ≤ eigenvalues j)
    := by
  have hLh : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL
  have hQ : (featureMatrix X L).IsHermitian := featureMatrix_isHermitian X hLh
  have hspec : eigenvalues = LinearMap.IsSymmetric.eigenvalues
      (isSymmetric_toEuclideanLin_iff.mpr hQ) finrank_euclideanSpace_fin :=
    eigenvalues_eq_spec _ hQ _ V horder hV heigen
  have hUstar : (V.submatrix id (Fin.castLE hd))ᵀ * V.submatrix id (Fin.castLE hd) = 1 := by
    rw [Matrix.transpose_submatrix,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hV]
    exact Matrix.submatrix_one _ (Fin.castLE_injective hd)
  have hQUstar : featureMatrix X L * V.submatrix id (Fin.castLE hd) =
      V.submatrix id (Fin.castLE hd) * diagonal (fun j ↦ eigenvalues (j.castLE hd)) := by
    ext i j
    have hmul : (featureMatrix X L * V) i ((Fin.castLE hd) j) =
        (V * diagonal eigenvalues) i ((Fin.castLE hd) j) := by rw [heigen]
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hmul ⊢
    exact hmul
  have htrUstar : ((V.submatrix id (Fin.castLE hd))ᵀ * featureMatrix X L *
      V.submatrix id (Fin.castLE hd)).trace =
      ∑ j : Fin d, eigenvalues (j.castLE hd) := by
    rw [Matrix.mul_assoc, hQUstar, ← Matrix.mul_assoc, hUstar, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hVQV : Vᵀ * featureMatrix X L * V = diagonal eigenvalues := by
    rw [Matrix.mul_assoc, heigen, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  refine ⟨hQ.isSymm, ?_, ?_, ⟨hUstar, htrUstar⟩, ?_, ?_⟩
  · intro U hU
    rw [hsic_linearKernel]
    exact one_div_mul_eq_div (α := ℝ) _ _
  · intro U hU
    rw [hspec]
    exact hQ.trace_le_sum_eigenvalues hd hU
  · intro hd₀ hdp hgap U hU heq
    rw [hspec] at hgap heq
    have heqUstar : ((V.submatrix id (Fin.castLE hd))ᵀ * featureMatrix X L *
        V.submatrix id (Fin.castLE hd)).trace =
        ∑ j : Fin d, LinearMap.IsSymmetric.eigenvalues (isSymmetric_toEuclideanLin_iff.mpr hQ)
          finrank_euclideanSpace_fin (j.castLE hdp.le) := by
      have h := htrUstar
      rw [hspec] at h
      exact h
    obtain ⟨S, hS⟩ := hQ.eq_leadingFrame_mul_of_gap hd₀ hdp hgap hUstar heqUstar
    obtain ⟨R, hR⟩ := hQ.eq_leadingFrame_mul_of_gap hd₀ hdp hgap hU heq
    have hSmul : S.val * (S⁻¹ : orthogonalGroup (Fin d) ℝ).val = 1 := by
      simp only [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    have hLF : Matrix.IsHermitian.leadingFrame hQ hdp.le =
        V.submatrix id (Fin.castLE hd) * (S⁻¹ : orthogonalGroup (Fin d) ℝ).val := by
      calc Matrix.IsHermitian.leadingFrame hQ hdp.le
          = Matrix.IsHermitian.leadingFrame hQ hdp.le * (S.val *
              (S⁻¹ : orthogonalGroup (Fin d) ℝ).val) := by rw [hSmul, Matrix.mul_one]
        _ = V.submatrix id (Fin.castLE hd) * (S⁻¹ : orthogonalGroup (Fin d) ℝ).val := by
          rw [← Matrix.mul_assoc, ← hS]
    refine ⟨S⁻¹ * R, ?_⟩
    rw [hR, hLF, Matrix.mul_assoc, ← Submonoid.coe_mul]
  · intro hLpsd
    refine ⟨featureMatrix_posSemidef X hLpsd, ?_⟩
    intro j
    have hdiag : (Vᵀ * featureMatrix X L * V) j j = eigenvalues j := by
      rw [hVQV, Matrix.diagonal_apply_eq]
    rw [← hdiag]
    have hpsd := (featureMatrix_posSemidef X hLpsd).conjTranspose_mul_mul_same V
    have hnn := hpsd.diag_nonneg (i := j)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hnn

end Domains.Biology.SupervisedPCA
