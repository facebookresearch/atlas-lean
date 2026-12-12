/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Positivity

/-! # Exact spectral errors of odd polar iterations

The finite-step proof applies the spectral-error formula to the signed diagonal
iterate, without taking absolute values of intermediate diagonal entries. The
worst-case proof uses a scalar maximizer on `[l,u]` and rectangular coordinate
frames with every singular value equal to that maximizer. It includes `l = u`.

Source: Amsel, Persson, Musco and Gower, <https://arxiv.org/pdf/2505.16932v5>,
(3)–(6) and Appendix E.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

open Set Polynomial

variable {m n r : ℕ}

private lemma l2_opNorm_mul_of_transpose_mul_self_eq_one
    (U : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin n) ℝ) (hU : Uᵀ * U = 1) :
    ‖U * D‖ = ‖D‖ := by
  have he : (U * D)ᴴ * (U * D) = Dᴴ * D := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have h := congrArg norm he
  rw [l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose_mul_self] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa only [pow_two] using h)

/-- Inserting a signed diagonal between two orthonormal column frames
preserves its spectral norm. This is valid also for rank zero.

Derived here from the operator norm of the column Gram matrix and
invariance under transposition.

Source: Amsel, Persson, Musco and Gower, <https://arxiv.org/pdf/2505.16932v5>, Appendix E. -/
theorem l2_opNorm_orthonormal_factors_diagonal
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : ‖U * diagonal d * Vᵀ‖ = ‖d‖ := by
  have htr {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : ‖Xᵀ‖ = ‖X‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose X
  rw [Matrix.mul_assoc, l2_opNorm_mul_of_transpose_mul_self_eq_one U _ hU,
    ← htr (diagonal d * Vᵀ), transpose_mul, transpose_transpose, diagonal_transpose,
    l2_opNorm_mul_of_transpose_mul_self_eq_one V _ hV, l2_opNorm_diagonal]

/-- Every action in the rectangular Gram-power calculus changes sign when
its input changes sign. Thus this same formula cannot encode a nonzero even
scalar rule uniformly on signed diagonal data.

Derived here because negating the input leaves its Gram matrix unchanged.

Source: Amsel, Persson, Musco and Gower, <https://arxiv.org/pdf/2505.16932v5>, §2. -/
theorem oddPolarPolynomialEval_neg_matrix (q : Polynomial ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    oddPolarPolynomialEval q (-X) = -(oddPolarPolynomialEval q X) := by
  simp only [oddPolarPolynomialEval, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The spectral error for a fixed diagonal output in the compact input
frames is the sup norm of its coordinate discrepancies from one.
The output diagonal can have either sign and can contain zeros.

Derived here by subtracting the two factorizations before taking the norm.

Source: Amsel, Persson, Musco and Gower, <https://arxiv.org/pdf/2505.16932v5>, Appendix E. -/
theorem l2_opNorm_polarFactor_sub_of_compact_svd
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s d : Fin r → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, 0 < s i) :
    ‖X.polarFactor - U * diagonal d * Vᵀ‖ = ‖fun i => 1 - d i‖ := by
  rw [hX, polarFactor_compact_svd U V s hU hV hs]
  have he : U * Vᵀ - U * diagonal d * Vᵀ = U * diagonal (fun i => 1 - d i) * Vᵀ := by
    have hd : (1 : Matrix (Fin r) (Fin r) ℝ) - diagonal d = diagonal (fun i => 1 - d i) := by
      rw [← diagonal_one, ← diagonal_sub]
    rw [← hd, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [he, l2_opNorm_orthonormal_factors_diagonal U V _ hU hV]

private lemma isGreatest_range_abs_pi {r : ℕ} (hr : 0 < r) (d : Fin r → ℝ) :
    IsGreatest (range fun i => |d i|) ‖d‖ := by
  have hn : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |d i|) hn
  have hb : ∀ j, |d j| ≤ ‖d‖ := by
    intro j
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm d j)
  have hnorm : ‖d‖ = |d i| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 ?_) (hb i)
    intro j
    simpa only [Real.norm_eq_abs] using hi j (Finset.mem_univ j)
  refine ⟨⟨i, hnorm.symm⟩, ?_⟩
  rintro x ⟨j, hj⟩
  rw [← hj]
  exact hb j

/-- On a positive-rank compact SVD, the spectral error after finitely many odd steps is the
largest of the scalar errors. The diagonal iterate itself is given by
`oddPolarPolynomialEval_iterate_factorization`, which also applies to signed diagonal data. -/
theorem oddPolarPolynomialEval_iterate_error (q : Polynomial ℝ) (k : ℕ)
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, 0 < s i) (hr : 0 < r) :
    let Y := (oddPolarPolynomialEval q)^[k] X
    let sₖ := fun i => (oddPolarScalarEval q)^[k] (s i)
    IsGreatest (range fun i => |1 - sₖ i|) ‖X.polarFactor - Y‖ := by
  dsimp only
  have he : (oddPolarPolynomialEval q)^[k] X =
      U * diagonal (fun i => (oddPolarScalarEval q)^[k] (s i)) * Vᵀ :=
    hX ▸ oddPolarPolynomialEval_iterate_factorization q U V s hU hV k
  rw [he, l2_opNorm_polarFactor_sub_of_compact_svd X U V s _ hU hV hX hs]
  exact isGreatest_range_abs_pi hr _

private def coordinateFrame {r m : ℕ} (h : r ≤ m) : Matrix (Fin m) (Fin r) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE h)

private lemma transpose_mul_coordinateFrame {r m : ℕ} (h : r ≤ m) :
    (coordinateFrame h)ᵀ * coordinateFrame h = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · have he : Fin.castLE h i = Fin.castLE h j ↔ i = j := (Fin.castLE_injective h).eq_iff
    simp [coordinateFrame, Matrix.one_apply, he]
  · intro a _ ha
    simp [coordinateFrame, Matrix.one_apply, ha]
  · simp

/-- Let $m,n\ge 1$ be integers and $0<l\le u$. Among real $m\times n$ matrices whose full
list of $\min(m,n)$ singular values lies in $[l,u]$, the largest spectral-norm distance
between the canonical polar factor and the odd action $p(X)=Xq(X^{\mathsf T}X)$ is
$\max_{x\in[l,u]}|1-xq(x^2)|$, and both maxima are attained. See *The Polar Express*,
arXiv:2505.16932v5, equations (3)–(6) and Appendix E, for the worst-case reduction. A
rectangular diagonal matrix with every singular value equal to a scalar maximizer attains the
matrix maximum. -/
theorem oddPolarPolynomialEval_worst_case (q : Polynomial ℝ)
    (hm : 0 < m) (hn : 0 < n) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    let admissible : Set (Matrix (Fin m) (Fin n) ℝ) := {X |
      ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ)
        (s : Fin (min m n) → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        X = U * diagonal s * Vᵀ ∧ ∀ i, s i ∈ Icc l u}
    ∃ e : ℝ, IsGreatest ((fun X => ‖X.polarFactor - oddPolarPolynomialEval q X‖) '' admissible) e ∧
      IsGreatest ((fun x => |1 - oddPolarScalarEval q x|) '' Icc l u) e := by
  dsimp only
  let err (x : ℝ) : ℝ := |1 - oddPolarScalarEval q x|
  have hc : Continuous err := by
    unfold err oddPolarScalarEval
    exact (continuous_const.sub (continuous_id.mul (q.continuous.comp (continuous_id.pow 2)))).abs
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) hc.continuousOn
  have hk : 0 < min m n := lt_min hm hn
  have herror (X : Matrix (Fin m) (Fin n) ℝ)
      (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ)
      (s : Fin (min m n) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
      (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, s i ∈ Icc l u) :
      IsGreatest (range fun i => err (s i)) ‖X.polarFactor - oddPolarPolynomialEval q X‖ := by
    have he : oddPolarPolynomialEval q X =
        U * diagonal (fun i => oddPolarScalarEval q (s i)) * Vᵀ :=
      hX ▸ oddPolarPolynomialEval_factorization q U V s hU hV
    rw [he, l2_opNorm_polarFactor_sub_of_compact_svd X U V s _ hU hV hX
      (fun i => hl.trans_le (hs i).1)]
    exact isGreatest_range_abs_pi hk _
  let U := coordinateFrame (min_le_left m n)
  let V := coordinateFrame (min_le_right m n)
  let X := U * diagonal (fun _ => a) * Vᵀ
  have hU : Uᵀ * U = 1 := transpose_mul_coordinateFrame _
  have hV : Vᵀ * V = 1 := transpose_mul_coordinateFrame _
  have hX := herror X U V (fun _ => a) hU hV rfl (fun _ => ha)
  refine ⟨err a, ⟨⟨X, ⟨U, V, fun _ => a, hU, hV, rfl, fun _ => ha⟩, ?_⟩, ?_⟩,
    ⟨⟨a, ha, rfl⟩, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hX.1
    exact hi.symm
  · rintro _ ⟨Y, ⟨U', V', s, hU', hV', hY, hs⟩, rfl⟩
    obtain ⟨i, hi⟩ := (herror Y U' V' s hU' hV' hY hs).1
    change ‖Y.polarFactor - oddPolarPolynomialEval q Y‖ ≤ err a
    rw [← hi]
    exact hmax (hs i)
  · rintro _ ⟨x, hx, rfl⟩
    exact hmax hx

end Matrix
