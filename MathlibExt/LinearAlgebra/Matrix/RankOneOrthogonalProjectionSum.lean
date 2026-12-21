/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.RealSchurHorn

/-!
# Sums of rank-one orthogonal projections

After factoring the positive semidefinite matrix as $XX^*$ with the prescribed number of
columns, change the column basis so that the Gram matrix has constant diagonal one. This uses
the real Schur–Horn converse on its eigenvalue diagonal, followed by complexification.
-/

namespace Matrix
namespace ProjectionSum

open Finset
open scoped ComplexOrder

private lemma ones_majorized {k : ℕ} (x : Fin k → ℝ) (hx : ∑ i, x i = k) (s : Finset (Fin k)) :
    ∃ t : Finset (Fin k), t.card = s.card ∧ ∑ _ ∈ s, (1 : ℝ) ≤ ∑ i ∈ t, x i := by
  classical
  cases k with
  | zero => exact ⟨s, rfl, by simp [Subsingleton.elim s ∅]⟩
  | succ k =>
    -- Among the cyclic translates of s, one has sum at least their average, namely |s|.
    have total : ∑ j, ∑ i ∈ s, x (i + j) = ∑ _ : Fin (k + 1), (s.card : ℝ) := by
      rw [sum_comm]
      have shift (i : Fin (k + 1)) : ∑ j, x (i + j) = k + 1 := by
        simpa using (Equiv.sum_comp (Equiv.addLeft i) x).trans hx
      simp [shift]; ring
    obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), (s.card : ℝ) ≤ ∑ i ∈ s, x (i + j) := by
      by_contra! h
      exact (sum_lt_sum_of_nonempty univ_nonempty (fun j _ ↦ h j)).ne total
    exact ⟨s.map (Equiv.addRight j).toEmbedding, card_map _, by simpa using hj⟩

private lemma gram_factor {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (ha : A.PosSemidef) (k : ℕ) (hr : A.rank ≤ k) :
    ∃ B : Matrix ι (Fin k) ℂ, B * Bᴴ = A := by
  classical
  let x := ha.isHermitian.eigenvalues
  let J := {i : ι // x i ≠ 0}
  obtain ⟨e⟩ : Nonempty (J ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by
    simpa [J, x, ← ha.isHermitian.rank_eq_card_non_zero_eigs] using hr)
  let D : Matrix ι (Fin k) ℂ := fun i ↦ if h : x i ≠ 0 then
    Pi.single (e ⟨i, h⟩) (Real.sqrt (x i) : ℂ) else 0
  have dd : D * Dᴴ = diagonal (fun i ↦ (x i : ℂ)) := by
    ext i j
    change D i ⬝ᵥ star (D j) = _
    by_cases hi : x i = 0
    · by_cases hij : i = j
      · subst j; simp [D, hi]
      · simp [D, hi, hij]
    · rw [show D i = _ from dite_eq_left hi, single_dotProduct]
      by_cases hij : i = j
      · subst j
        simpa [D, hi, RCLike.star_def, ← Complex.ofReal_mul] using
          Real.mul_self_sqrt (show 0 ≤ x i from ha.eigenvalues_nonneg i)
      · by_cases hj : x j = 0
        · simp [D, hj, hij]
        · have ne : e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val (e.injective h))
          simp [D, hj, Pi.single_eq_of_ne ne, hij]
  let U := ha.isHermitian.eigenvectorUnitary
  refine ⟨U.val * D, ?_⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, dd]
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, star_eq_conjTranspose, U, x,
    Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using ha.isHermitian.spectral_theorem.symm

private lemma normalize_columns {ι : Type*} [Fintype ι] {k : ℕ} (B : Matrix ι (Fin k) ℂ)
    (ht : (Bᴴ * B).trace = k) : ∃ V : Matrix ι (Fin k) ℂ,
    V * Vᴴ = B * Bᴴ ∧ ∀ j, (Vᴴ * V) j j = 1 := by
  classical
  let G := Bᴴ * B
  have hG : G.IsHermitian := isHermitian_conjTranspose_mul_self _
  let x := hG.eigenvalues
  have total : ∑ i, x i = k := by
    have h := hG.trace_eq_sum_eigenvalues.symm.trans ht
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_sum, Complex.ofReal_natCast, RCLike.ofReal_eq_complex_ofReal, x]
      using h
  obtain ⟨Q, hQ, diag⟩ := exists_orthogonal_diagonal_of_majorization x (fun _ ↦ 1)
    (by simpa using total.symm) (ones_majorized x total)
  let U := hG.eigenvectorUnitary
  let L := Complex.ofRealHom.mapMatrix (m := Fin k)
  let R := L Q
  have adj : Rᴴ = L Qᵀ := by ext i j; simp [R, L, conjTranspose_apply, RCLike.star_def]
  have rr : R * Rᴴ = 1 := by
    rw [adj, ← map_mul L, (mem_orthogonalGroup_iff _ _).mp hQ, map_one]
  have uu : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.prop
  have spectral : U.valᴴ * G * U.val = L (diagonal x) := by
    simpa [L, diagonal_map, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def, U, x] using
      hG.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨B * U.val * R, ?_, fun j ↦ ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc _ = B * (U.val * (R * Rᴴ) * U.valᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [rr, uu]
  · have gram : (B * U.val * R)ᴴ * (B * U.val * R) = L (Qᵀ * diagonal x * Q) := by
      rw [conjTranspose_mul, conjTranspose_mul]
      calc _ = Rᴴ * (U.valᴴ * G * U.val) * R := by simp only [G, Matrix.mul_assoc]
           _ = _ := by rw [spectral, adj, map_mul, map_mul]
    rw [gram]; change (↑((Qᵀ * diagonal x * Q) j j) : ℂ) = 1; rw [diag]; rfl

private lemma column_norm {ι τ : Type*} [Fintype ι] (V : Matrix ι τ ℂ) (j : τ) :
    (Vᴴ * V) j j = (‖WithLp.toLp 2 (V.col j)‖ : ℂ) ^ 2 := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (V.col j)
  calc _ = inner ℂ u u := dotProduct_comm _ _
       _ = _ := inner_self_eq_norm_sq_to_K u

private lemma sum_columns {ι τ : Type*} [Fintype τ] (V : Matrix ι τ ℂ) :
    (∑ j, vecMulVec (V.col j) (star (V.col j))) = V * Vᴴ := by
  ext i l; simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply]

end ProjectionSum

open scoped ComplexOrder in
/-- **Sums of a prescribed number of rank-one orthogonal projections.** A complex square matrix
is a sum of exactly $k$ operators $u_j u_j^*$ with unit vectors $u_j$ if and only if it is
positive semidefinite, has trace $k$, and has rank at most $k$. The summands are individually
orthogonal projections; their ranges need not be mutually orthogonal. The empty sum is allowed.

Source: X. Cao, J. Fang and Z. Yao, *On finite sums of projections and Dixmier's averaging theorem
for type II₁ factors*, J. Funct. Anal. 287 (2024), 110568, DOI `10.1016/j.jfa.2024.110568`,
[§1, p. 1 of arXiv:2012.00440v2](https://arxiv.org/pdf/2012.00440v2#page=1), state the
finite-dimensional criterion for sums of projections and attribute it to P. A. Fillmore [6]
(not read). The fixed-count rank-one form is derived here. -/
public theorem exists_sum_unit_outerProducts_iff {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (k : ℕ) :
    (∃ u : Fin k → EuclideanSpace ℂ ι, (∀ j, ‖u j‖ = 1) ∧
      ∑ j, vecMulVec (u j).ofLp (star (u j).ofLp) = A) ↔
      A.PosSemidef ∧ A.trace = k ∧ A.rank ≤ k := by
  classical
  constructor
  · rintro ⟨u, hu, rfl⟩
    let V : Matrix ι (Fin k) ℂ := fun i j ↦ u j i
    have eq : (∑ j, vecMulVec (u j).ofLp (star (u j).ofLp)) = V * Vᴴ :=
      ProjectionSum.sum_columns V
    rw [eq]
    refine ⟨posSemidef_self_mul_conjTranspose _, ?_, (rank_mul_le_left _ _).trans ?_⟩
    · rw [trace_mul_comm, trace]; simp only [diag_apply, ProjectionSum.column_norm]
      change ∑ j, (‖u j‖ : ℂ) ^ 2 = _; simp [hu]
    · simpa using V.rank_le_card_width
  · rintro ⟨ha, ht, hr⟩
    obtain ⟨B, hb⟩ := ProjectionSum.gram_factor A ha k hr
    obtain ⟨V, hv, diag⟩ := ProjectionSum.normalize_columns B (by rwa [trace_mul_comm, hb])
    refine ⟨fun j ↦ WithLp.toLp 2 (V.col j), fun j ↦ ?_, (ProjectionSum.sum_columns V).trans
      (hv.trans hb)⟩
    have h := diag j; rw [ProjectionSum.column_norm] at h
    have h' : ‖WithLp.toLp 2 (V.col j)‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (WithLp.toLp 2 (V.col j))]

end Matrix
