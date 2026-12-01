/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.TorsionAngles

import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Matrix form of an orthogonal transformation

A linear isometry `T` of a finite-dimensional real inner product space has an orthonormal basis in
which its matrix is block-diagonal, with `1 × 1` blocks `1` or `-1` and `2 × 2` rotation blocks
`!![cos θ, -sin θ; sin θ, cos θ]` with `0 < θ < π`, the angles being in nondecreasing order and
forming the torsion angles of `T`. Equivalently, every real orthogonal matrix is conjugate in the
orthogonal group to such a block-diagonal matrix, after relabelling the basis.

The blocks come from `LinearIsometryEquiv.exists_isRotationBlock`, each with an adapted
orthonormal basis, sorted by angle with `Tuple.sort` and assembled with Mathlib's
`DirectSum.IsInternal.collectedOrthonormalBasis`.

## Main definitions

* `Matrix.IsRotationBlockMatrix θ R`: the entry pattern of a rotation block of angle `θ` (`cos θ`
  on the diagonal, `∓ sin θ` at `(0, 1)` and `(1, 0)`, `0` elsewhere). The predicate does not fix
  the size of `R`; the normal-form theorems use it at sizes `1` and `2`, where it says that `R` is
  the `1 × 1` or `2 × 2` rotation block of angle `θ`.

## Main results

* `LinearIsometryEquiv.exists_orthonormalBasis_toMatrix_eq_blockDiagonal'`: the matrix form of a
  linear isometry, with sorted angles equal to its torsion angles.
* `Matrix.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_blockDiagonal'`: the normal form
  of an orthogonal matrix.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, §5.4.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Module Submodule Matrix
open scoped InnerProductSpace RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `Matrix.IsRotationBlockMatrix θ R` says that the entries of `R : Matrix (Fin d) (Fin d) ℝ` are
`cos θ` on the diagonal, `-sin θ` at `(0, 1)`, `sin θ` at `(1, 0)` and `0` elsewhere. It is used
for `d = 1`, where `R = !![cos θ]`, and `d = 2`, where `R = !![cos θ, -sin θ; sin θ, cos θ]`. -/
def Matrix.IsRotationBlockMatrix (θ : ℝ) {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ p q : Fin d, R p q =
    if p = q then Real.cos θ
      else if p.val = 0 ∧ q.val = 1 then -Real.sin θ
      else if p.val = 1 ∧ q.val = 0 then Real.sin θ else 0

private lemma exists_adapted_basis (T : V ≃ₗᵢ[ℝ] V) {W : Submodule ℝ V}
    (hW : T.IsRotationBlock W) :
    ∃ (d : ℕ) (θ : ℝ) (b : OrthonormalBasis (Fin d) ℝ W),
      0 ≤ θ ∧ θ ≤ Real.pi ∧
        ((d = 1 ∧ (θ = 0 ∨ θ = Real.pi)) ∨ (d = 2 ∧ 0 < θ ∧ θ < Real.pi)) ∧
        ∀ p q : Fin d, ⟪(b p : V), T (b q : V)⟫ =
          if p = q then Real.cos θ
            else if p.val = 0 ∧ q.val = 1 then -Real.sin θ
            else if p.val = 1 ∧ q.val = 0 then Real.sin θ else 0 := by
  obtain ⟨-, hcases⟩ := hW
  rcases hcases with ⟨hfr, ε, hε, hT⟩ | ⟨e₁, e₂, θ, hθ0, hθπ, he₁, he₂, he12, hspan, hTe₁, hTe₂⟩
  · -- Line block: any orthonormal basis of the line is adapted.
    set b : OrthonormalBasis (Fin 1) ℝ W :=
      (stdOrthonormalBasis ℝ W).reindex (finCongr hfr) with hb
    have hnorm : ∀ p : Fin 1, ‖(b p : V)‖ = 1 := fun p => b.orthonormal.1 p
    have hact : ∀ q : Fin 1, T (b q : V) = ε • (b q : V) := fun q => hT _ (b q).2
    rcases hε with rfl | rfl
    · refine ⟨1, 0, b, le_refl 0, Real.pi_pos.le, Or.inl ⟨rfl, Or.inl rfl⟩, fun p q => ?_⟩
      have hpq : p = q := Subsingleton.elim p q
      subst hpq
      simp [hact, hnorm]
    · refine ⟨1, Real.pi, b, Real.pi_pos.le, le_refl _, Or.inl ⟨rfl, Or.inr rfl⟩,
        fun p q => ?_⟩
      have hpq : p = q := Subsingleton.elim p q
      subst hpq
      simp [hact, hnorm]
  · -- Rotation plane: the basis `e₁, e₂` itself is adapted.
    have he₁W : e₁ ∈ W := hspan ▸ Submodule.subset_span (Set.mem_insert e₁ {e₂})
    have he₂W : e₂ ∈ W := hspan ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    set v : Fin 2 → W := ![⟨e₁, he₁W⟩, ⟨e₂, he₂W⟩] with hv
    have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12
    have hon : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hv, he₁, he₂, he12, he21]
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      intro x _
      have hx : (x : V) ∈ Submodule.span ℝ {e₁, e₂} := hspan.symm ▸ x.2
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
      have hxeq : x = a • v 0 + b • v 1 := Subtype.ext (by simpa [hv] using hab.symm)
      rw [hxeq]
      exact add_mem (smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
    set b : OrthonormalBasis (Fin 2) ℝ W := OrthonormalBasis.mk hon hsp with hb
    have hb0 : (b 0 : V) = e₁ := by simp [hb, hv]
    have hb1 : (b 1 : V) = e₂ := by simp [hb, hv]
    refine ⟨2, θ, b, hθ0.le, hθπ.le, Or.inr ⟨rfl, hθ0, hθπ⟩, fun p q => ?_⟩
    fin_cases p <;> fin_cases q <;>
      simp [hb0, hb1, hTe₁, hTe₂, inner_add_right, inner_smul_right, he₁, he₂, he12, he21]

private theorem orthogonal_matrix_form (T : V ≃ₗᵢ[ℝ] V) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℝ V) (d : Fin k → ℕ) (θ : Fin k → ℝ)
      (b : OrthonormalBasis (Σ i, Fin (d i)) ℝ V) (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ),
      (∀ i j, i ≠ j → (W i).IsOrtho (W j)) ∧ (⨆ i, W i) = ⊤ ∧
      (∀ i, T.IsRotationBlock (W i)) ∧ Monotone θ ∧
      (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi ∧
        ((d i = 1 ∧ (θ i = 0 ∨ θ i = Real.pi)) ∨ (d i = 2 ∧ 0 < θ i ∧ θ i < Real.pi))) ∧
      (∀ i, Matrix.IsRotationBlockMatrix (θ i) (R i)) ∧
      (∀ (i : Fin k) (j : Fin (d i)), b ⟨i, j⟩ ∈ W i) ∧
      LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap = Matrix.blockDiagonal' R := by
  obtain ⟨k, W, horth, hsup, hblock⟩ := T.exists_isRotationBlock
  have had := fun i => exists_adapted_basis T (hblock i)
  choose d θ bW hθ0 hθπ hcasesform using had
  set σ : Fin k ≃ Fin k := Tuple.sort θ with hσ
  set W' : Fin k → Submodule ℝ V := fun i => W (σ i) with hW'
  set d' : Fin k → ℕ := fun i => d (σ i) with hd'
  set θ' : Fin k → ℝ := fun i => θ (σ i) with hθ'
  have horth' : ∀ i j, i ≠ j → (W' i).IsOrtho (W' j) :=
    fun i j hij => horth _ _ (fun h => hij (σ.injective h))
  have hsup' : (⨆ i, W' i) = ⊤ := by
    change (⨆ i, W (σ i)) = ⊤
    rw [Equiv.iSup_comp σ]
    exact hsup
  have hblock' : ∀ i, T.IsRotationBlock (W' i) := fun i => hblock _
  have hof : OrthogonalFamily ℝ (fun i => W' i) fun i => (W' i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise fun i j hij => horth' i j hij
  have hint : DirectSum.IsInternal fun i => W' i :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hof.independent hsup'
  set b : OrthonormalBasis (Σ i, Fin (d' i)) ℝ V :=
    hint.collectedOrthonormalBasis hof (fun i => bW (σ i)) with hb
  have hB : ∀ a : Σ i, Fin (d' i), (b a : V) = ((bW (σ a.1) a.2 : W' a.1) : V) := by
    intro a
    simp [hb, DirectSum.IsInternal.collectedOrthonormalBasis]
  set R : ∀ i, Matrix (Fin (d' i)) (Fin (d' i)) ℝ := fun i =>
    LinearMap.toMatrix (bW (σ i)).toBasis (bW (σ i)).toBasis
      ((T.toLinearMap).restrict (hblock' i).1) with hR
  have hRin : ∀ (i : Fin k) (p q : Fin (d' i)),
      R i p q = ⟪(bW (σ i) p : V), T (bW (σ i) q : V)⟫ := by
    intro i p q
    simp only [hR, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rfl
  refine ⟨k, W', d', θ', b, R, horth', hsup', hblock', Tuple.monotone_sort θ,
    fun i => ⟨hθ0 _, hθπ _, (hcasesform _).1⟩,
    fun i p q => by rw [hRin]; exact (hcasesform _).2 p q,
    fun i j => by rw [hB]; exact (bW (σ i) j).2, ?_⟩
  ext ⟨i, p⟩ ⟨j, q⟩
  have hL : LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap ⟨i, p⟩ ⟨j, q⟩
      = ⟪(bW (σ i) p : V), T (bW (σ j) q : V)⟫ := by
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hB]
    rfl
  rw [hL]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.blockDiagonal'_apply_eq, hRin]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    exact (horth' i j hij).inner_eq (bW (σ i) p).2 ((hblock' j).1 (bW (σ j) q).2)

/-- **Matrix form of an orthogonal transformation.** For a linear isometry `T` of a
finite-dimensional real inner product space `V` there are:
* a decomposition `W : Fin k → Submodule ℝ V` of `V` into rotation blocks of `T`, of dimensions
  `d i ∈ {1, 2}`;
* a monotone family of angles `θ i = T.rotationBlockAngle (W i)`, with `θ i ∈ {0, π}` when
  `d i = 1` and `0 < θ i < π` when `d i = 2`, whose multiset is `T.torsionAngles`;
* an orthonormal basis `b` of `V` indexed by `Σ i, Fin (d i)`, with `b ⟨i, j⟩ ∈ W i`, and
  matrices `R i` with `Matrix.IsRotationBlockMatrix (θ i) (R i)`,

such that the matrix of `T` in the basis `b` is `Matrix.blockDiagonal' R`. -/
theorem LinearIsometryEquiv.exists_orthonormalBasis_toMatrix_eq_blockDiagonal' (T : V ≃ₗᵢ[ℝ] V) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℝ V) (d : Fin k → ℕ) (θ : Fin k → ℝ)
      (b : OrthonormalBasis (Σ i, Fin (d i)) ℝ V) (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ),
      T.IsRotationBlockDecomposition W ∧ Monotone θ ∧
      (∀ i, θ i = T.rotationBlockAngle (W i)) ∧
      (Finset.univ : Finset (Fin k)).val.map θ = T.torsionAngles ∧
      (∀ i, (d i = 1 ∧ (θ i = 0 ∨ θ i = Real.pi)) ∨ (d i = 2 ∧ 0 < θ i ∧ θ i < Real.pi)) ∧
      (∀ i, Matrix.IsRotationBlockMatrix (θ i) (R i)) ∧
      (∀ (i : Fin k) (j : Fin (d i)), b ⟨i, j⟩ ∈ W i) ∧
      LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap = Matrix.blockDiagonal' R := by
  obtain ⟨k, W, d, θ, b, R, horth, hsup, hblock, hmono, hbnd, hrot, hmem, hmat⟩ :=
    orthogonal_matrix_form T
  have hW : T.IsRotationBlockDecomposition W :=
    LinearIsometryEquiv.isRotationBlockDecomposition_iff.mpr ⟨horth, hsup, hblock⟩
  have hang : ∀ i, θ i = T.rotationBlockAngle (W i) := by
    intro i
    have hd : 0 < d i := by rcases (hbnd i).2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    set u : V := b ⟨i, ⟨0, hd⟩⟩
    have hu1 : ‖u‖ = 1 := b.orthonormal.1 _
    have hentry : ⟪u, T u⟫ = Real.cos (θ i) := by
      have h := congrFun (congrFun hmat ⟨i, ⟨0, hd⟩⟩) ⟨i, ⟨0, hd⟩⟩
      rw [Matrix.blockDiagonal'_apply_eq, hrot i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis] at h
      exact h
    have hc := LinearIsometryEquiv.cos_rotationBlockAngle (hblock i) (hmem i ⟨0, hd⟩) hu1
    rw [real_inner_comm, hentry] at hc
    exact Real.injOn_cos ⟨(hbnd i).1, (hbnd i).2.1⟩
      (LinearIsometryEquiv.rotationBlockAngle_mem_Icc (hblock i)) hc.symm
  refine ⟨k, W, d, θ, b, R, hW, hmono, hang, ?_, fun i ↦ (hbnd i).2.2, hrot, hmem, hmat⟩
  rw [← hW.blockAngles_eq_torsionAngles, LinearIsometryEquiv.blockAngles_eq_map]
  exact Multiset.map_congr rfl fun i _ ↦ hang i

/-- The linear isometry of `EuclideanSpace ℝ (Fin n)` given by an orthogonal matrix. -/
private noncomputable def orthogonalMatrixIsometry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A, Unitary.map_mem _ hA⟩

private lemma orthogonalMatrixIsometry_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    orthogonalMatrixIsometry A hA x i = (A *ᵥ x.ofLp) i := rfl

/-- **Normal form of an orthogonal matrix.** For every `A ∈ O(n)` there are `P ∈ O(n)`, block sizes
`d : Fin k → ℕ` with `∑ i, d i = n`, a monotone family of angles `θ i ∈ [0, π]` (with
`θ i ∈ {0, π}` when `d i = 1` and `0 < θ i < π` when `d i = 2`) and matrices `R i` with
`Matrix.IsRotationBlockMatrix (θ i) (R i)` such that `Pᵀ * A * P` is the block-diagonal matrix with
blocks `R 0, R 1, …` placed consecutively along the diagonal: it is
`Matrix.blockDiagonal' R` reindexed along `finSigmaFinEquiv : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i)`
followed by `finCongr`. -/
theorem Matrix.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_blockDiagonal' {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ), P ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ∃ (k : ℕ) (d : Fin k → ℕ) (θ : Fin k → ℝ) (hsum : ∑ i, d i = n)
        (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ),
        Monotone θ ∧
        (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi ∧
          ((d i = 1 ∧ (θ i = 0 ∨ θ i = Real.pi)) ∨ (d i = 2 ∧ 0 < θ i ∧ θ i < Real.pi))) ∧
        (∀ i, Matrix.IsRotationBlockMatrix (θ i) (R i)) ∧
        Pᵀ * A * P = Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
          (finSigmaFinEquiv.trans (finCongr hsum)) (Matrix.blockDiagonal' R) := by
  obtain ⟨k, W, d, θ, b, R, hW, hmono, hang, -, hcases, hrot, -, hmat⟩ :=
    (orthogonalMatrixIsometry A hA).exists_orthonormalBasis_toMatrix_eq_blockDiagonal'
  have hbnd : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi ∧
      ((d i = 1 ∧ (θ i = 0 ∨ θ i = Real.pi)) ∨ (d i = 2 ∧ 0 < θ i ∧ θ i < Real.pi)) := fun i ↦
    ⟨hang i ▸ (LinearIsometryEquiv.rotationBlockAngle_mem_Icc (hW.isRotationBlock i)).1,
      hang i ▸ (LinearIsometryEquiv.rotationBlockAngle_mem_Icc (hW.isRotationBlock i)).2,
      hcases i⟩
  have hcard : Fintype.card (Σ i, Fin (d i)) = n := by
    rw [← Module.finrank_eq_card_basis b.toBasis, finrank_euclideanSpace_fin]
  have hsum : ∑ i, d i = n := by
    rw [← hcard, Fintype.card_sigma]
    simp
  set e : (Σ i, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum) with he
  refine ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (b.reindex e).toBasis,
    ?_, k, d, θ, hsum, R,
    hmono, hbnd, hrot, ?_⟩
  · exact OrthonormalBasis.toMatrix_orthonormalBasis_mem_orthogonal
      (EuclideanSpace.basisFun (Fin n) ℝ) (b.reindex e)
  · set b' : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b.reindex e with hb'
    set P : Matrix (Fin n) (Fin n) ℝ :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b'.toBasis with hP
    have hdot : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, v⟫ = ∑ s, u s * v s := by
      intro u v
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    have hPentry : ∀ r q : Fin n, P r q = b' q r := by
      intro r q
      rw [hP, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis]
    have hentry : ∀ p q : Fin n,
        (Pᵀ * A * P) p q = ⟪b' p, orthogonalMatrixIsometry A hA (b' q)⟫ := by
      intro p q
      have hstep : (Pᵀ * A * P) p q
          = ∑ s, b' p s * orthogonalMatrixIsometry A hA (b' q) s := by
        calc (Pᵀ * A * P) p q = ∑ r, ∑ s, (b' p s * A s r) * b' q r := by
              simp [Matrix.mul_apply, Matrix.transpose_apply, hPentry, Finset.sum_mul]
          _ = ∑ s, ∑ r, (b' p s * A s r) * b' q r := Finset.sum_comm
          _ = ∑ s, b' p s * orthogonalMatrixIsometry A hA (b' q) s := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [orthogonalMatrixIsometry_apply]
              have hmul : (A *ᵥ (b' q).ofLp) s = ∑ r, A s r * (b' q) r := by
                simp [mulVec, dotProduct]
              rw [hmul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [mul_assoc]
      rw [hstep, hdot]
    ext p q
    rw [hentry]
    have hRHS : Matrix.reindex e e (Matrix.blockDiagonal' R) p q
        = ⟪b (e.symm p), orthogonalMatrixIsometry A hA (b (e.symm q))⟫ := by
      rw [Matrix.reindex_apply, ← hmat, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rfl
    rw [hRHS]
    have hb'p : b' p = b (e.symm p) := by simp [hb']
    have hb'q : b' q = b (e.symm q) := by simp [hb']
    rw [hb'p, hb'q]
