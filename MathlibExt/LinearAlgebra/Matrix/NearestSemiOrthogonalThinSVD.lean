/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonal

/-!
# Nearest semi-orthogonal matrices from a thin singular value decomposition

For a real `m × n` matrix `G` with `k = min m n`, a thin singular value decomposition
`G = U * diagonal σ * Vᵀ` has `k` orthonormal columns in each of `U` and `V`. The product
`U * Vᵀ` is then a semi-orthogonal matrix nearest to `G` in Frobenius norm: the trace pairing of
any semi-orthogonal `A` with `G` is `∑ i, σ i * (Vᵀ * Aᵀ * U) i i`, each diagonal entry is at most
one, and `U * Vᵀ` attains all of them. At deficient rank, flipping the right singular vectors with
zero weight gives a second minimizer.

## References

* Jeremy Bernstein and Laker Newhouse, *Old Optimizer, New Norm: An Anthology*,
  arXiv:2409.20325v2, Proposition 4 and Appendix B, equations (44)–(47).
-/

@[expose] public section

namespace WantedExt.LinearAlgebra.NearestSemiOrthogonalWanted

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

/-- **Thin singular value decomposition of a real matrix.**
The matrices $U$ and $V$ each have $\min(m, n)$ orthonormal columns ($U^{\mathsf{T}} U = I$ and
$V^{\mathsf{T}} V = I$), the weights $\sigma$ are nonnegative, and
$G = U \operatorname{diag}(\sigma) V^{\mathsf{T}}$. Columns for zero singular values are included;
ordering the weights is unnecessary. -/
def IsThinSVD {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (min m n)) ℝ)
    (V : Matrix (Fin n) (Fin (min m n)) ℝ) (σ : Fin (min m n) → ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧
    G = U * Matrix.diagonal σ * Vᵀ

/-- A diagonal entry of `Xᵀ * Y` is at most one when the matching columns of `X` and `Y` are
unit vectors. -/
private theorem transpose_mul_apply_self_le_one {p k : ℕ} (X Y : Matrix (Fin p) (Fin k) ℝ)
    (i : Fin k) (hX : (Xᵀ * X) i i = 1) (hY : (Yᵀ * Y) i i = 1) : (Xᵀ * Y) i i ≤ 1 := by
  simp only [Matrix.mul_apply, transpose_apply] at hX hY ⊢
  have hsq : 0 ≤ ∑ b, (X b i - Y b i) ^ (2 : ℕ) :=
    Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : ∑ b, (X b i - Y b i) ^ (2 : ℕ) =
      ∑ b, X b i * X b i - 2 * ∑ b, X b i * Y b i + ∑ b, Y b i * Y b i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  linarith

/-- In a factorization `G = U * diagonal σ * Vᵀ`, the trace pairing of `A` with `G` is the
`σ`-weighted sum of the diagonal of `Vᵀ * Aᵀ * U`. -/
private theorem trace_transpose_mul_eq_sum {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) (σ : Fin k → ℝ) :
    trace (Aᵀ * (U * diagonal σ * Vᵀ)) = ∑ i, (Vᵀ * Aᵀ * U) i i * σ i := by
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [trace, diag_apply, mul_diagonal]

/-- The trace pairing of a semi-orthogonal matrix with a thin singular value decomposition is at
most the sum of the weights. -/
private theorem trace_le_sum_of_isThinSVD {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin n) (Fin (min m n)) ℝ}
    {σ : Fin (min m n) → ℝ} (h : IsThinSVD G U V σ) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSemiOrthogonal) : trace (Aᵀ * G) ≤ ∑ i, σ i := by
  obtain ⟨hU, hV, hσ, hG⟩ := h
  rw [hG, trace_transpose_mul_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hdiag : (Vᵀ * Aᵀ * U) i i ≤ 1 := by
    rcases (isSemiOrthogonal_iff A).mp hA with hr | hc
    · have h := transpose_mul_apply_self_le_one V (Aᵀ * U) i (by rw [hV, one_apply_eq]) ?_
      · simpa only [Matrix.mul_assoc] using h
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A,
        hr, Matrix.one_mul, hU, one_apply_eq]
    · have h := transpose_mul_apply_self_le_one (A * V) U i ?_ (by rw [hU, one_apply_eq])
      · simpa only [transpose_mul, Matrix.mul_assoc] using h
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hc, Matrix.one_mul, hV,
        one_apply_eq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiag (hσ i)

/-- The product of the singular vector matrices of a thin singular value decomposition is
semi-orthogonal. -/
private theorem isSemiOrthogonal_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin n) (Fin (min m n)) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : (U * Vᵀ).IsSemiOrthogonal := by
  rcases le_total m n with hmn | hnm
  · have hUU : U * Uᵀ = 1 :=
      (mul_eq_one_comm_of_card_eq _ _ _ (by simp [Nat.min_eq_left hmn])).mp hU
    refine (isSemiOrthogonal_iff _).mpr (Or.inl ?_)
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV,
      Matrix.one_mul, hUU]
  · have hVV : V * Vᵀ = 1 :=
      (mul_eq_one_comm_of_card_eq _ _ _ (by simp [Nat.min_eq_right hnm])).mp hV
    refine (isSemiOrthogonal_iff _).mpr (Or.inr ?_)
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU,
      Matrix.one_mul, hVV]

/-- The thin product `U * Vᵀ` of a thin singular value decomposition is a nearest semi-orthogonal
matrix. -/
private theorem isNearestSemiOrthogonal_of_isThinSVD {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin n) (Fin (min m n)) ℝ}
    {σ : Fin (min m n) → ℝ} (h : IsThinSVD G U V σ) :
    G.IsNearestSemiOrthogonal (U * Vᵀ) := by
  have hS := isSemiOrthogonal_mul_transpose (m := m) (n := n) h.1 h.2.1
  have htr : trace ((U * Vᵀ)ᵀ * G) = ∑ i, σ i := by
    obtain ⟨hU, hV, -, hG⟩ := h
    have hW : Vᵀ * (U * Vᵀ)ᵀ * U = 1 := by
      rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hV, Matrix.one_mul, hU]
    rw [hG, trace_transpose_mul_eq_sum, hW]
    simp only [one_apply_eq, one_mul]
  refine (isNearestSemiOrthogonal_iff _ _).mpr ⟨hS, fun B hB => ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hS.frobenius_sub_sq, hB.frobenius_sub_sq]
  linarith [trace_le_sum_of_isThinSVD h hB]

/-- **Nearest semi-orthogonal matrices.** Let $G$ be a real $m \times n$ matrix and
$k = \min(m, n)$, and call $A$ semi-orthogonal if $A A^{\mathsf{T}} = I_m$ or
$A^{\mathsf{T}} A = I_n$. Then:

1. Every semi-orthogonal $A$ satisfies
   $\|A - G\|_F^2 = k - 2 \operatorname{tr}(A^{\mathsf{T}} G) + \|G\|_F^2$.
2. For every thin singular value decomposition $G = U \operatorname{diag}(\sigma) V^{\mathsf{T}}$
   ($k$ orthonormal columns in each of $U$ and $V$, weights $\sigma_i \ge 0$, unordered, zero
   weights included): every semi-orthogonal $A$ has
   $\operatorname{tr}(A^{\mathsf{T}} G) \le \sum_i \sigma_i$, and $U V^{\mathsf{T}}$ is a
   semi-orthogonal matrix nearest to $G$ in Frobenius norm. If moreover
   $\operatorname{rank} G < k$, some weight $\sigma_j$ is zero, and negating every column of $V$
   with zero weight gives a matrix $V'$ such that
   $G = U \operatorname{diag}(\sigma) V'^{\mathsf{T}}$ is again a thin singular value
   decomposition, $U V'^{\mathsf{T}}$ is again a nearest semi-orthogonal matrix, and
   $U V'^{\mathsf{T}} \ne U V^{\mathsf{T}}$.
3. The nearest semi-orthogonal matrix is unique if and only if $\operatorname{rank} G = k$.
4. If $\operatorname{rank} G = k$, a matrix is a nearest semi-orthogonal matrix exactly when it is
   the canonical polar factor of $G$.

The dimensions may be zero.

Source: J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology*,
arXiv:2409.20325v2, Proposition 4, equation (17), and Appendix B, equations (44)–(47).

Source: N. J. Higham, *Functions of Matrices: Theory and Computation*,
SIAM (2008), Chapter 8, Theorems 8.3–8.4. -/
public theorem nearest_semi_orthogonal {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) :
    let k := min m n
    (∀ A : Matrix (Fin m) (Fin n) ℝ, Matrix.IsSemiOrthogonal A →
      ‖A - G‖ ^ (2 : ℕ) = (k : ℝ) - 2 * Matrix.trace (Aᵀ * G) + ‖G‖ ^ (2 : ℕ)) ∧
    (∀ (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
        (σ : Fin k → ℝ), IsThinSVD G U V σ →
      (∀ A : Matrix (Fin m) (Fin n) ℝ, Matrix.IsSemiOrthogonal A →
        Matrix.trace (Aᵀ * G) ≤ ∑ i, σ i) ∧
      Matrix.IsNearestSemiOrthogonal G (U * Vᵀ) ∧
      (G.rank < k → (∃ j : Fin k, σ j = 0) ∧
        let V' : Matrix (Fin n) (Fin k) ℝ :=
          Matrix.of fun i l => if σ l = 0 then -V i l else V i l
        IsThinSVD G U V' σ ∧ Matrix.IsNearestSemiOrthogonal G (U * V'ᵀ) ∧
          U * V'ᵀ ≠ U * Vᵀ)) ∧
    ((∃! A : Matrix (Fin m) (Fin n) ℝ, Matrix.IsNearestSemiOrthogonal G A) ↔ G.rank = k) ∧
    (G.rank = k → ∀ A : Matrix (Fin m) (Fin n) ℝ,
      Matrix.IsNearestSemiOrthogonal G A ↔ A = Matrix.polarFactor G) := by
  intro k
  refine ⟨fun A hA => hA.frobenius_sub_sq G, fun U V σ h => ?_,
    existsUnique_isNearestSemiOrthogonal_iff G,
    fun hfull A => isNearestSemiOrthogonal_iff_eq_polarFactor_of_fullRank G A hfull⟩
  refine ⟨fun A hA => trace_le_sum_of_isThinSVD h hA,
    isNearestSemiOrthogonal_of_isThinSVD h, fun hlt => ?_⟩
  obtain ⟨hU, hV, hσ, hG⟩ := h
  have hzero : ∃ j : Fin k, σ j = 0 := by
    classical
    by_contra hne
    push Not at hne
    have hD : Uᵀ * G * V = diagonal σ := by
      rw [hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc,
        hV, Matrix.mul_one]
    have hrank : (diagonal σ).rank = k := by
      rw [rank_diagonal, Fintype.card_congr (Equiv.subtypeUnivEquiv hne), Fintype.card_fin]
    have hle : (diagonal σ).rank ≤ G.rank := by
      rw [← hD]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    omega
  refine ⟨hzero, ?_⟩
  intro V'
  let s : Fin k → ℝ := fun l => if σ l = 0 then -1 else 1
  have hV' : V' = V * diagonal s := by
    ext i l
    by_cases hl : σ l = 0 <;> simp [V', s, mul_diagonal, hl]
  have hss : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    by_cases hl : σ l = 0 <;> simp [s, hl]
  have hσs : diagonal σ * diagonal s = diagonal σ := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext l
    by_cases hl : σ l = 0 <;> simp [s, hl]
  have hV'T : V'ᵀ = diagonal s * Vᵀ := by
    rw [hV', transpose_mul, diagonal_transpose]
  have hsvd : IsThinSVD G U V' σ := by
    refine ⟨hU, ?_, hσ, ?_⟩
    · rw [hV'T, hV', Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, hss]
    · rw [hV'T, ← Matrix.mul_assoc, Matrix.mul_assoc U, hσs, hG]
  refine ⟨hsvd, isNearestSemiOrthogonal_of_isThinSVD hsvd, fun heq => ?_⟩
  obtain ⟨j, hj⟩ := hzero
  have h1 : Uᵀ * (U * V'ᵀ) * V = diagonal s := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul, hV'T, Matrix.mul_assoc, hV, Matrix.mul_one]
  have h2 : Uᵀ * (U * Vᵀ) * V = 1 := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul, hV]
  have h3 := congrFun (congrFun (h1.symm.trans (heq ▸ h2)) j) j
  norm_num [s, hj] at h3

end WantedExt.LinearAlgebra.NearestSemiOrthogonalWanted
