/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonal
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
import MathlibExt.LinearAlgebra.Matrix.PolarDecompositionGL

/-! # The support projections and inverse square-root formulas for the canonical polar factor -/

@[expose] public section

namespace Matrix

open scoped MatrixOrder

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
private abbrev blockSVD {m n r : ℕ} (U : Mat m r) (s : Fin r → ℝ) (V : Mat n r) : Mat m n :=
  U * diagonal s * Vᵀ

private lemma block_trans {m n r : ℕ} (U : Mat m r) (s : Fin r → ℝ) (V : Mat n r) :
    (blockSVD U s V)ᵀ = blockSVD V s U := by simp [blockSVD, transpose_mul, Matrix.mul_assoc]

private lemma block_one {m n r : ℕ} (U : Mat m r) (V : Mat n r) :
    blockSVD U 1 V = U * Vᵀ := by simp [blockSVD]

private lemma block_mul {m n l r : ℕ} (U : Mat m r) (V : Mat n r) (W : Mat l r) (s t : Fin r → ℝ)
    (hV : Vᵀ * V = 1) : blockSVD U s V * blockSVD V t W = blockSVD U (s * t) W := by
  simp only [blockSVD, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal s) (diagonal t), diagonal_mul_diagonal]; rfl

private lemma block_pos {n r : ℕ} (V : Mat n r) {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (blockSVD V s V).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hs).mul_mul_conjTranspose_same V

private lemma gram_sqrt {m n r : ℕ} (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ i, 0 < s i) :
    CFC.sqrt ((blockSVD U s V)ᵀ * blockSVD U s V) = blockSVD V s V := by
  apply CFC.sqrt_unique _ (block_pos V fun i => (hs i).le).nonneg
  rw [block_trans, block_mul _ _ _ _ _ hU, block_mul _ _ _ _ _ hV]

private lemma block_pinv {n r : ℕ} (V : Mat n r) (s : Fin r → ℝ) (hV : Vᵀ * V = 1)
    (hs : ∀ i, 0 < s i) : (blockSVD V s V).moorePenrose = blockSVD V s⁻¹ V := by
  symm
  apply IsMoorePenroseInverse.eq_moorePenrose
  have h1 : s * s⁻¹ = 1 := funext fun j => mul_inv_cancel₀ (hs j).ne'
  have h2 : s⁻¹ * s = 1 := funext fun j => inv_mul_cancel₀ (hs j).ne'
  simp only [IsMoorePenroseInverse, block_mul _ _ _ _ _ hV, h1, h2, one_mul, block_trans, and_self]

-- The range of U diag(s) Vᵀ is that of U: multiplying on the right by V diag(1/s)
-- provides a right inverse to the coefficient map. The orthogonal projector is U Uᵀ.
private lemma project_range {m n r : ℕ} (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ j, 0 < s j) (y : EuclideanSpace ℝ (Fin m)) :
    (U * Uᵀ).toEuclideanLin y =
      (LinearMap.range (blockSVD U s V).toEuclideanLin).starProjection y := by
  let G := blockSVD U s V
  let T := U.toEuclideanLin
  let S := Uᵀ.toEuclideanLin
  have hST : S ∘ₗ T = LinearMap.id := by rw [← toLpLin_mul 2 2 2, hU, toLpLin_one]
  have hleft : G * (V * diagonal s⁻¹) = U := by
    simp only [G, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
      diagonal_mul_diagonal, show (fun i => s i * s⁻¹ i) = 1 from
        funext fun i => mul_inv_cancel₀ (hs i).ne', diagonal_one', Matrix.mul_one]
  have hRange : G.toEuclideanLin.range = T.range := by
    apply le_antisymm
    · change (toLpLin 2 2 (U * diagonal s * Vᵀ)).range ≤ _
      rw [Matrix.mul_assoc, toLpLin_mul 2 2 2]
      exact LinearMap.range_comp_le_range _ _
    · rw [show T = toLpLin 2 2 (G * (V * diagonal s⁻¹)) from congrArg (toLpLin 2 2) hleft.symm,
        toLpLin_mul 2 2 2]
      exact LinearMap.range_comp_le_range _ _
  change _ = G.toEuclideanLin.range.starProjection y
  rw [toLpLin_mul 2 2 2]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hRange]; exact LinearMap.mem_range_self T _
  intro w hw
  rw [hRange] at hw
  obtain ⟨w, rfl⟩ := hw
  have hadj : T.adjoint = S := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  change inner ℝ (y - T (S y)) (T w) = 0
  rw [← LinearMap.adjoint_inner_left, hadj, map_sub, ← LinearMap.comp_apply, hST,
    LinearMap.id_apply, sub_self, inner_zero_left]

private lemma frame_full {m r : ℕ} {U : Mat m r} (h : Uᵀ * U = 1) : U * Uᵀ = 1 ↔ r = m := by
  constructor
  · intro hh
    have hm := (rank_mul_le_left U Uᵀ).trans U.rank_le_card_width
    have hr := (rank_mul_le_left Uᵀ U).trans Uᵀ.rank_le_card_width
    rw [hh, rank_one] at hm
    rw [h, rank_one] at hr
    simpa using le_antisymm hr hm
  · rintro rfl
    exact mul_eq_one_comm.mp h

private lemma frame_semi {m n r : ℕ} {U : Mat m r} {V : Mat n r} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) : (U * Vᵀ).IsSemiOrthogonal ↔ r = min m n := by
  have h₁ : (U * Vᵀ) * (U * Vᵀ)ᵀ = U * Uᵀ := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
  have h₂ : (U * Vᵀ)ᵀ * (U * Vᵀ) = V * Vᵀ := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have hrm := (rank_mul_le_left Uᵀ U).trans Uᵀ.rank_le_card_width
  have hrn := (rank_mul_le_left Vᵀ V).trans Vᵀ.rank_le_card_width
  simp only [hU, hV, rank_one, Fintype.card_fin] at hrm hrn
  rw [isSemiOrthogonal_iff, h₁, h₂, frame_full hU, frame_full hV]; omega

-- Moving in and out of orthonormal frames preserves the rank of the diagonal, including its zeros.
private lemma frame_rank {m n r : ℕ} (U : Mat m r) (V : Mat n r) (d : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : (blockSVD U d V).rank = (diagonal d).rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have h : Uᵀ * blockSVD U d V * V = diagonal d := by
      simp [blockSVD, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, hV]
    rw [← h]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma thin_dichotomy {m n : ℕ} (G : Mat m n) (hsemi : G.polarFactor.IsSemiOrthogonal ↔
    G.rank = min m n) (U : Mat m (min m n)) (V : Mat n (min m n)) (d : Fin (min m n) → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ j, 0 ≤ d j) (hG : G = blockSVD U d V) :
    (U * Vᵀ).IsSemiOrthogonal ∧ (U * Vᵀ = G.polarFactor ↔ G.rank = min m n) ∧
    (G.rank < min m n → ∃ U' : Mat m (min m n), U'ᵀ * U' = 1 ∧ G = blockSVD U' d V ∧
      (∀ j, d j ≠ 0 → U'.col j = U.col j) ∧ U' * Vᵀ ≠ U * Vᵀ) := by
  classical
  have hthin := (frame_semi hU hV).mpr rfl
  have hcard : G.rank = Fintype.card {j // d j ≠ 0} := by
    rw [hG, frame_rank _ _ _ hU hV, rank_diagonal]
  have hall : G.rank = min m n ↔ ∀ j, d j ≠ 0 := by
    rw [hcard, Fintype.card_subtype]
    simpa only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_implies] using
      (Finset.card_filter_eq_iff (s := Finset.univ) (p := fun j => d j ≠ 0))
  refine ⟨hthin, ⟨fun he => hsemi.mp (he ▸ hthin), fun h => ?_⟩, ?_⟩
  · rw [hG]
    exact (polarFactor_compact_svd U V d hU hV fun i =>
      lt_of_le_of_ne (hd i) ((hall.mp h) i).symm).symm
  intro hr
  obtain ⟨j, hj⟩ : ∃ j, d j = 0 := by simpa using not_forall.mp (hall.not.mp hr.ne)
  let e : Fin (min m n) → ℝ := fun i => if i = j then -1 else 1
  let D := diagonal e
  have hDD : D * D = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (α := ℝ) using 2
    funext i; by_cases hi : i = j <;> simp [e, hi]
  have hDd : D * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; by_cases hi : i = j <;> simp [e, hi, hj]
  refine ⟨U * D, ?_, ?_, ?_, ?_⟩
  · rw [transpose_mul, show Dᵀ = D from diagonal_transpose _, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, hDD]
  · rw [hG]; simp only [blockSVD, Matrix.mul_assoc, hDd]
  · intro i hi; funext l
    have hij : i ≠ j := fun he => hi (he ▸ hj)
    simp [D, col, mul_diagonal, e, hij]
  · intro he
    have hD := congrArg (fun X : Mat m n => Uᵀ * X * V) he
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, hV,
      Matrix.mul_one] at hD
    have := congrArg (fun X : Mat (min m n) (min m n) => X j j) hD
    norm_num [D, e] at this

/-- **Properties of the canonical polar factor.** Suppose $G=U_r\Sigma_rV_r^{\mathsf T}$ is a
compact singular value decomposition of a real $m\times n$ matrix of rank $r$. Write $P$ for
the canonical polar factor, $H=(G^{\mathsf T}G)^{1/2}$, and $K=(GG^{\mathsf T})^{1/2}$.
Then $P=U_rV_r^{\mathsf T}=GH^+=K^+G$, where $+$ denotes the Moore–Penrose inverse. In
particular the result does not depend on the singular vectors chosen. One has $G=PH$ and
$H=V_r\Sigma_rV_r^{\mathsf T}$. The matrices $P^{\mathsf T}P$ and $PP^{\mathsf T}$ are the
orthogonal projections onto the row space and column space of $G$, respectively.

The factor $P$ is semi-orthogonal exactly when $r=\min(m,n)$, and $P(cG)=P(G)$ for $c>0$.
For an invertible square $G$, the pair $(P,H)$ is the unique factorization into an orthogonal
factor followed by a symmetric positive definite factor. In a thin SVD with $\min(m,n)$ slots,
the product of the two singular frames is always semi-orthogonal. It agrees with $P$ precisely
at full rank; otherwise different choices on the zero slots give different products even with
all positive slots fixed. In Frobenius norm $P$ is the unique nearest semi-orthogonal matrix
at full rank; below full rank no such minimizer is unique.

Source: N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*, ICLR 2026,
§1.1, (1), p. 2, and the notation for a rank-reduced SVD on p. 4
(https://arxiv.org/pdf/2505.16932v5). These give the singular-vector product convention.
The remaining claims are derived here: both pseudo-inverse formulas, reconstruction and
projections, the rank and null-slot distinctions, the invertible-square characterization,
positive rescaling, and the Frobenius nearest-matrix qualification. -/
theorem canonical_polar_factor_properties {m n r : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hr : G.rank = r) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ i, 0 < s i)
    (hf : G = U * diagonal s * Vᵀ) :
    let P := G.polarFactor
    let H := CFC.sqrt (Gᵀ * G)
    let K := CFC.sqrt (G * Gᵀ)
    P = U * Vᵀ ∧ P = G * H.moorePenrose ∧ P = K.moorePenrose * G ∧ G = P * H ∧
    (∀ x, (Pᵀ * P).toEuclideanLin x = Gᵀ.toEuclideanLin.range.starProjection x) ∧
    (∀ y, (P * Pᵀ).toEuclideanLin y = G.toEuclideanLin.range.starProjection y) ∧
    (P.IsSemiOrthogonal ↔ r = min m n) ∧ (∀ c : ℝ, 0 < c → (c • G).polarFactor = P) ∧
    H = V * diagonal s * Vᵀ ∧
    (∀ h : m = n, let g := G.submatrix (Fin.cast h.symm) id
                  let o := P.submatrix (Fin.cast h.symm) id
                  IsUnit g.det → o ∈ orthogonalGroup (Fin n) ℝ ∧ H.PosDef ∧ g = o * H ∧
                    ∀ q t, q ∈ orthogonalGroup (Fin n) ℝ → t.PosDef → g = q * t → q = o ∧ t = H) ∧
    (∀ (u : Matrix (Fin m) (Fin (min m n)) ℝ) (v : Matrix (Fin n) (Fin (min m n)) ℝ)
      (d : Fin (min m n) → ℝ), uᵀ * u = 1 → vᵀ * v = 1 → (∀ j, 0 ≤ d j) →
      G = u * diagonal d * vᵀ → (u * vᵀ).IsSemiOrthogonal ∧ (u * vᵀ = P ↔ r = min m n) ∧
      (r < min m n → ∃ u' : Matrix (Fin m) (Fin (min m n)) ℝ, u'ᵀ * u' = 1 ∧
        G = u' * diagonal d * vᵀ ∧ (∀ j, d j ≠ 0 → u'.col j = u.col j) ∧ u' * vᵀ ≠ u * vᵀ)) ∧
    (∃ Q, G.IsNearestSemiOrthogonal Q) ∧
    ((∃! Q, G.IsNearestSemiOrthogonal Q) ↔ r = min m n) ∧
    (r = min m n → ∀ Q, G.IsNearestSemiOrthogonal Q ↔ Q = P) := by
  intro P H K
  have hG : G = blockSVD U s V := hf
  have ht : Gᵀ = blockSVD V s U := by rw [hG, block_trans]
  have hP : P = U * Vᵀ := by
    change G.polarFactor = _; rw [hf]; exact polarFactor_compact_svd U V s hU hV hs
  have hPb : P = blockSVD U 1 V := hP.trans (block_one ..).symm
  have hH : H = blockSVD V s V := by
    change CFC.sqrt (Gᵀ * G) = _; rw [hG]; exact gram_sqrt U V s hU hV hs
  have hK : K = blockSVD U s U := by
    change CFC.sqrt (G * Gᵀ) = _
    simpa only [← ht, transpose_transpose] using gram_sqrt V U s hV hU hs
  have h1 : s * s⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (hs i).ne'
  have h2 : s⁻¹ * s = 1 := funext fun i => inv_mul_cancel₀ (hs i).ne'
  have hPH : G = P * H := by rw [hPb, hH, block_mul _ _ _ _ _ hV, one_mul, hG]
  have hsemi : P.IsSemiOrthogonal ↔ r = min m n := hP ▸ frame_semi hU hV
  refine ⟨hP, ?_, ?_, hPH, ?_, ?_, hsemi, ?_, hH, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG, hH, block_pinv _ _ hV hs, block_mul _ _ _ _ _ hV, h1, ← hPb]
  · rw [hG, hK, block_pinv _ _ hU hs, block_mul _ _ _ _ _ hU, h2, ← hPb]
  · intro x
    rw [hPb, block_trans, block_mul _ _ _ _ _ hU, one_mul, block_one]
    simpa only [← ht] using project_range V U s hV hU hs x
  · intro y
    rw [hPb, block_trans, block_mul _ _ _ _ _ hV, one_mul, block_one]
    simpa only [← hG] using project_range U V s hU hV hs y
  · intro c hc
    have he : c • G = blockSVD U (c • s) V := by
      rw [hG]; simp only [blockSVD, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact he ▸ (polarFactor_compact_svd U V (c • s) hU hV fun i => mul_pos hc (hs i)).trans hP.symm
  · rintro rfl g o hunit
    change IsUnit G.det at hunit
    change P ∈ orthogonalGroup (Fin m) ℝ ∧ H.PosDef ∧ G = P * H ∧ _
    have hu := (isUnit_iff_isUnit_det G).mpr hunit
    have hpos := (hH ▸ block_pos V fun i => (hs i).le).posDef_iff_isUnit.mpr
      (isUnit_of_mul_isUnit_right (hPH ▸ hu))
    have hfull : G.rank = m := by simpa using G.rank_of_isUnit hu
    have ho : P ∈ orthogonalGroup (Fin m) ℝ := by
      have h := hsemi.mpr (by simpa [← hr] using hfull)
      apply (mem_orthogonalGroup_iff' ..).mpr
      exact ((isSemiOrthogonal_iff P).mp h).elim (fun he => mul_eq_one_comm.mp he) id
    obtain ⟨q₀, t₀, _, _, _, huniq⟩ :=
      MathlibExt.LinearAlgebra.Matrix.PolarDecompositionGLWanted.polar_decomposition_gl_real G hunit
    have hcan := huniq P H ho hpos hPH
    exact ⟨ho, hpos, hPH, fun q t hq hpos' hqt =>
      ⟨(huniq q t hq hpos' hqt).1.trans hcan.1.symm, (huniq q t hq hpos' hqt).2.trans hcan.2.symm⟩⟩
  · intro u v d hu hv hd hg
    simpa only [hr] using thin_dichotomy G (hr ▸ hsemi) u v d hu hv hd hg
  · obtain ⟨u, v, d, hd, hz, hu, hv, hg⟩ :=
      MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition m n G
    exact ⟨_, isNearestSemiOrthogonal_of_svd hu hv hd hz hg⟩
  · simpa only [← hr] using existsUnique_isNearestSemiOrthogonal_iff G
  · intro h Q
    exact isNearestSemiOrthogonal_iff_eq_polarFactor_of_fullRank G Q (hr.trans h)

end Matrix
