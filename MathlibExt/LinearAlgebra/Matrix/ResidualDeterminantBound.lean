/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
import MathlibExt.Analysis.InnerProductSpace.LinearSystemBackwardError

/-!
# A shifted determinant bounded by an eigenvector residual

Use the last singular value for the tested direction and bound the other singular values
individually. The optimal residual is also attained by a rank-at-most-one eigenvalue perturbation.
-/

open Module LinearMap Finset
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
open MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted
open MathlibExt.Analysis.InnerProductSpace.LinearSystemBackwardError

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private lemma low_of_kernel {n : ℕ} (hd : finrank ℂ E = n + 1) (T S : E →ₗ[ℂ] E)
    (hs : S.ker ≠ ⊥) : T.singularValues n ≤ ‖(T - S).toContinuousLinearMap‖ := by
  have hr := S.finrank_range_add_finrank_ker
  have hk : 0 < finrank ℂ S.ker := Submodule.one_le_finrank_iff.mpr hs
  rw [← eckartYoung_best_rank_approx_operator_norm T n]
  exact csInf_le ⟨0, fun r ⟨L, _, h⟩ => h ▸ norm_nonneg _⟩ ⟨S, by omega, rfl⟩

/-- **Least singular value as a minimum on the unit sphere.** For a complex endomorphism on
an $(n + 1)$-dimensional inner product space, the last (zero-based index $n$) singular value
is the least value of $\|Tx\|$ over all unit vectors $x$, including when $T$ is singular. -/
public theorem isLeast_norm_unit_eq_last_singularValue {n : ℕ} (hd : finrank ℂ E = n + 1)
    (T : E →ₗ[ℂ] E) : IsLeast {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = r} (T.singularValues n) := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  let j := Fin.last n
  have hx := b.orthonormal.1 j
  refine ⟨⟨b j, hx, ?_⟩, ?_⟩
  · have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hd j
    have hi := congrArg (fun y : E => (inner ℂ y (b j)).re) h
    change RCLike.re (inner ℂ (T.adjoint (T (b j))) (b j)) =
      (inner ℂ ((_ : ℂ) • b j) (b j)).re at hi
    rw [T.adjoint_inner_left, ← norm_sq_eq_re_inner, inner_smul_left, inner_self_eq_norm_sq_to_K,
      hx] at hi
    have he := T.sq_singularValues_fin hd j
    apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg n)).mp
    change T.singularValues n ^ 2 = _ at he
    simpa using hi.trans (by simpa using he.symm)
  · rintro r ⟨x, hx, rfl⟩
    have hne : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨D, hD, hn⟩ := (isLeast_norm_backward_error T.toContinuousLinearMap 0 hne).1
    let S := T + D.toLinearMap
    have hs : S.ker ≠ ⊥ := fun e => hne (by
      have h : x ∈ S.ker := hD; rwa [e, Submodule.mem_bot] at h)
    have h := low_of_kernel hd T S hs
    have hn' : ‖D‖ = ‖T x‖ := by simpa [hx] using hn
    apply le_trans h; rw [show T - S = -D.toLinearMap by dsimp [S]; abel, map_neg, norm_neg]
    change ‖D‖ ≤ _; exact hn'.le

end LinearMap

namespace Matrix

private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma shift_op {n : ℕ} (A : Mat n) (z : ℂ) :
    (z • 1 - A).toEuclideanLin = z • LinearMap.id - A.toEuclideanLin := by
  rw [map_sub, map_smul, show (1 : Mat n).toEuclideanLin = LinearMap.id from toLpLin_one 2]

private lemma shifted_sv {n : ℕ} (A : Mat (n + 1)) (z : ℂ) (k : ℕ) :
    (A - z • 1).toEuclideanLin.singularValues k ≤ ‖z‖ + A.toEuclideanLin.singularValues k := by
  let I : E (n + 1) →ₗ[ℂ] E (n + 1) := LinearMap.id
  have h := singularValues_add_le A.toEuclideanLin (-(z • I)) k
  have hn : ‖(-(z • I)).toContinuousLinearMap‖ = ‖z‖ := by
    rw [map_neg, norm_neg]; change ‖z • ContinuousLinearMap.id ℂ (E (n + 1))‖ = _
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
  rw [hn, ← sub_eq_add_neg] at h
  rw [map_sub, map_smul, show (1 : Mat (n + 1)).toEuclideanLin = LinearMap.id from toLpLin_one 2]
  simpa only [I, add_comm] using h

/-- **Shifted determinant bound for a unit-vector residual.** Let $A$ be a square complex
matrix of positive size $N$, let $z\in\mathbb C$, and let $v$ be a Euclidean unit vector.
Writing $s_1(A)\ge\cdots\ge s_N(A)$, one has
$|\det(zI-A)|\le\|(zI-A)v\|_2\prod_{j=1}^{N-1}(|z|+s_j(A))$. The product is empty for
$N=1$. Neither invertibility nor a nonzero shift is required.

Source: O. F. Bandtlow and A. Güven, *Explicit upper bounds for the spectral distance of two
trace class operators*, Linear Algebra Appl. 466 (2015), 329–342, DOI 10.1016/j.laa.2014.10.008,
read in [arXiv:1510.05638v1](https://arxiv.org/pdf/1510.05638v1#page=4), Proposition 3.2 and
Remark 3.3, (8)–(10), pp. 4–5. They give an eigenvalue-perturbation bound; the formulation for
any tested unit vector and all shifts is derived here. -/
public theorem norm_det_shift_le_residual_prod {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : ℂ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : ‖v‖ = 1) :
    ‖(z • 1 - A).det‖ ≤ ‖z • v - A.toEuclideanLin v‖ *
      ∏ j ∈ range n, (‖z‖ + A.toEuclideanLin.singularValues j) := by
  let B := (A - z • 1).toEuclideanLin
  have hd : finrank ℂ (E (n + 1)) = n + 1 := by simp
  have hp := B.normDet_eq_prod_singularValues; rw [B.normDet_eq_norm_det, hd, prod_range_succ] at hp
  have hl := (B.isLeast_norm_unit_eq_last_singularValue hd).2 (show ‖B v‖ ∈ _ from ⟨v, hv, rfl⟩)
  have he : B v = A.toEuclideanLin v - z • v := by
    dsimp only [B]; rw [map_sub, map_smul,
      show (1 : Mat (n + 1)).toEuclideanLin = LinearMap.id from toLpLin_one 2]; rfl
  have hdet : B.det = (A - z • 1).det := LinearMap.det_toLpLin 2 _
  rw [← neg_sub A (z • 1), det_neg, norm_mul]
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hdet, hp, mul_comm]; rw [he, norm_sub_rev] at hl
  apply mul_le_mul hl _ (prod_nonneg fun i _ => B.singularValues_nonneg i) (norm_nonneg _)
  exact prod_le_prod₀ (fun i _ => B.singularValues_nonneg i) (fun i _ => shifted_sv A z i)

/-- **Rank-one attainment of eigenvalue backward error.** Let $A$ be a complex square matrix
of positive size and fix a shift $z$. The least residual $\|(zI-A)v\|_2$ over unit vectors
and the least operator norm of any perturbation $D$ making $z$ an eigenvalue of $A+D$ both
equal the smallest singular value of $zI-A$. A perturbation of rank at most one attains the
minimum; it is zero if $z$ is already an eigenvalue. -/
public theorem isLeast_eigenvalue_perturbation_rank_one {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : ℂ) :
    let δ := (z • 1 - A).toEuclideanLin.singularValues n
    IsLeast {t : ℝ | ∃ v : EuclideanSpace ℂ (Fin (n + 1)),
      ‖v‖ = 1 ∧ ‖z • v - A.toEuclideanLin v‖ = t} δ ∧
    IsLeast {t : ℝ | ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Module.End.HasEigenvalue (A + D).toEuclideanLin z ∧
      ‖D.toEuclideanLin.toContinuousLinearMap‖ = t} δ ∧
    ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, D.rank ≤ 1 ∧
      Module.End.HasEigenvalue (A + D).toEuclideanLin z ∧
      ‖D.toEuclideanLin.toContinuousLinearMap‖ = δ := by
  intro δ
  let B := (z • 1 - A).toEuclideanLin
  have hd : finrank ℂ (E (n + 1)) = n + 1 := by simp
  have hvect (x) : B x = z • x - A.toEuclideanLin x := by rw [show B = _ from shift_op A z]; rfl
  have hmin := B.isLeast_norm_unit_eq_last_singularValue hd
  obtain ⟨v, hv, hσ⟩ := hmin.1
  let P := InnerProductSpace.rankOne ℂ (B v) v
  let D : Mat (n + 1) := toEuclideanLin.symm P.toLinearMap
  have hD : D.toEuclideanLin = P.toLinearMap := toEuclideanLin.apply_symm_apply _
  have rankD : D.rank ≤ 1 := by
    rw [show D = _ from InnerProductSpace.symm_toEuclideanLin_rankOne (B v) v]
    exact rank_vecMulVec_le _ _
  have hnorm : ‖D.toEuclideanLin.toContinuousLinearMap‖ = δ := by
    rw [hD]; change ‖P‖ = _; rw [InnerProductSpace.norm_rankOne, hv, mul_one]; exact hσ
  have heig : Module.End.HasEigenvalue (A + D).toEuclideanLin z := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => ?_⟩
    · rw [map_add, LinearMap.add_apply, hD]; change A.toEuclideanLin v + P v = _
      have hself : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
      simp only [P, InnerProductSpace.rankOne_apply, hself, one_smul, hvect]; abel
    · rw [h, norm_zero] at hv; exact zero_ne_one hv
  refine ⟨?_, ⟨⟨D, heig, hnorm⟩, ?_⟩, ⟨D, rankD, heig, hnorm⟩⟩
  · simpa only [hvect] using hmin
  · rintro t ⟨D', hz, rfl⟩
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    let S := B - D'.toEuclideanLin
    have hk : x ∈ S.ker := by
      have hy := hx.apply_eq_smul
      rw [map_add, LinearMap.add_apply] at hy
      change B x - D'.toEuclideanLin x = 0; rw [hvect, ← hy]; abel
    have hne : S.ker ≠ ⊥ := fun e => hx.2 (by rwa [e, Submodule.mem_bot] at hk)
    simpa [S] using LinearMap.low_of_kernel hd B S hne

end Matrix
