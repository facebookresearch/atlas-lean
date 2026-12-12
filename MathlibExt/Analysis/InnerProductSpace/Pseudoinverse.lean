/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.Hermitian
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose

/-!
# Pseudoinverse and minimum-norm least squares

Only the domain of the linear map needs to be finite-dimensional. In real orthonormal
coordinates the resulting operator agrees with the rectangular matrix Moore–Penrose inverse.

## References

* S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §6C, 6.67–6.70,
  pp. 220–222: https://linear.axler.net/LADR4e.pdf
-/

@[expose] public section

namespace LinearMap

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

open Submodule

/-- **Pseudoinverse of a linear map.** Let $T:V\to W$ be linear between real or complex inner
product spaces, with $V$ finite-dimensional. To define $T^\dagger:W\to V$, project $w$ onto
$T(V)$ and take its preimage under the isomorphism from $(\ker T)^\perp$ to $T(V)$ induced by
$T$. Neither space is required to be nonzero, and $W$ need not be finite-dimensional.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.67–6.68, pp. 220–221
(https://linear.axler.net/LADR4e.pdf). -/
noncomputable def pseudoinverse (T : V →ₗ[𝕜] W) : W →ₗ[𝕜] V :=
  let e : T.kerᗮ ≃ₗ[𝕜] T.range :=
    LinearEquiv.ofBijective (T.rangeRestrict.domRestrict T.kerᗮ) <| by
      constructor
      · apply injective_domRestrict_iff.mpr
        rw [T.ker_rangeRestrict]
        exact T.ker.isCompl_orthogonal.disjoint.symm
      · rintro ⟨_, x, rfl⟩
        refine ⟨⟨x - T.ker.starProjection x, sub_starProjection_mem_orthogonal x⟩, Subtype.ext ?_⟩
        change T (x - T.ker.starProjection x) = T x
        rw [map_sub, show T (T.ker.starProjection x) = 0 from T.ker.starProjection_apply_mem x,
          sub_zero]
  T.kerᗮ.subtype ∘ₗ e.symm.toLinearMap ∘ₗ T.range.orthogonalProjectionOnto.toLinearMap

private theorem pseudoinverse_mem (T : V →ₗ[𝕜] W) (w : W) : T.pseudoinverse w ∈ T.kerᗮ := by
  unfold pseudoinverse
  exact Subtype.property _

/-- **Projection onto the range.** For a linear map $T:V\to W$ between real or complex inner
product spaces with $V$ finite-dimensional, $T\circ T^\dagger$ is the orthogonal projection
of $W$ onto the range of $T$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.69(b), p. 221
(https://linear.axler.net/LADR4e.pdf). -/
theorem comp_pseudoinverse (T : V →ₗ[𝕜] W) :
    T ∘ₗ T.pseudoinverse = T.range.starProjection.toLinearMap := by
  ext w
  unfold pseudoinverse
  extract_lets e
  exact congrArg Subtype.val (e.apply_symm_apply (T.range.orthogonalProjectionOnto w))

/-- **Projection perpendicular to the kernel.** For a linear map $T:V\to W$ between real or
complex inner product spaces with $V$ finite-dimensional, $T^\dagger\circ T$ is the orthogonal
projection of $V$ onto $(\ker T)^\perp$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.69(c), p. 221
(https://linear.axler.net/LADR4e.pdf). -/
theorem pseudoinverse_comp (T : V →ₗ[𝕜] W) :
    T.pseudoinverse ∘ₗ T = T.kerᗮ.starProjection.toLinearMap := by
  ext v
  symm
  apply eq_starProjection_of_mem_orthogonal (pseudoinverse_mem T _)
  apply T.ker.le_orthogonal_orthogonal
  change T (v - T.pseudoinverse (T v)) = 0
  rw [map_sub, ← comp_apply, comp_pseudoinverse]
  exact sub_eq_zero.mpr ((starProjection_eq_self_iff.mpr (T.mem_range_self v)).symm)

/-- **Pseudoinverse of an isomorphism.** If $T:V\to W$ is a linear isomorphism between real
or complex inner product spaces and $V$ is finite-dimensional, then $T^\dagger=T^{-1}$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.69(a), p. 221
(https://linear.axler.net/LADR4e.pdf). -/
theorem pseudoinverse_linearEquiv (e : V ≃ₗ[𝕜] W) :
    e.toLinearMap.pseudoinverse = e.symm.toLinearMap := by
  ext w
  apply e.injective
  calc
    e (e.toLinearMap.pseudoinverse w) = e.toLinearMap.range.starProjection w :=
      LinearMap.congr_fun (comp_pseudoinverse e.toLinearMap) w
    _ = e (e.symm w) := by
      rw [e.apply_symm_apply, starProjection_eq_self_iff]
      exact ⟨e.symm w, e.apply_symm_apply w⟩

private theorem projection_best (U : Submodule 𝕜 W) [U.HasOrthogonalProjection] (w y : W)
    (hy : y ∈ U) : ‖U.starProjection w - w‖ ≤ ‖y - w‖ ∧
      (‖U.starProjection w - w‖ = ‖y - w‖ ↔ y = U.starProjection w) := by
  have hp : U.starProjection (y - w) = y - U.starProjection w := by
    rw [map_sub, starProjection_eq_self_iff.mpr hy]
  have hq : Uᗮ.starProjection (y - w) = U.starProjection w - w := by
    rw [starProjection_orthogonal_val, hp]; abel
  rw [← hq]
  refine ⟨Uᗮ.norm_starProjection_apply_le _, ?_⟩
  rw [← Uᗮ.mem_iff_norm_starProjection, ← U.ker_starProjection]
  change U.starProjection (y - w) = 0 ↔ _
  rw [hp, sub_eq_zero]

/-- **Least-squares residual and all minimizers.** Let $T:V\to W$ be linear between real or
complex inner product spaces with $V$ finite-dimensional. For any $w\in W$ and $v\in V$,
$\|TT^\dagger w-w\|\le\|Tv-w\|$. Equality holds precisely when $v-T^\dagger w\in\ker T$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.70(a), p. 222
(https://linear.axler.net/LADR4e.pdf). -/
theorem pseudoinverse_leastSquares (T : V →ₗ[𝕜] W) (w : W) (v : V) :
    ‖T (T.pseudoinverse w) - w‖ ≤ ‖T v - w‖ ∧
      (‖T (T.pseudoinverse w) - w‖ = ‖T v - w‖ ↔ v - T.pseudoinverse w ∈ T.ker) := by
  have hp : T (T.pseudoinverse w) = T.range.starProjection w :=
    LinearMap.congr_fun (comp_pseudoinverse T) w
  simpa only [mem_ker, map_sub, sub_eq_zero, hp] using
    projection_best T.range w (T v) (T.mem_range_self v)

/-- **Least norm among least-squares solutions.** Let $T:V\to W$ be linear between real or
complex inner product spaces with $V$ finite-dimensional. If $v-T^\dagger w\in\ker T$ for
$w\in W$ and $v\in V$, then $\|T^\dagger w\|\le\|v\|$, with equality precisely for $v=T^\dagger w$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.70(b), p. 222
(https://linear.axler.net/LADR4e.pdf). -/
theorem pseudoinverse_minNorm (T : V →ₗ[𝕜] W) (w : W) (v : V)
    (h : v - T.pseudoinverse w ∈ T.ker) :
    ‖T.pseudoinverse w‖ ≤ ‖v‖ ∧ (‖T.pseudoinverse w‖ = ‖v‖ ↔ v = T.pseudoinverse w) := by
  have hp := eq_starProjection_of_mem_orthogonal (pseudoinverse_mem T w)
    (T.ker.le_orthogonal_orthogonal h)
  rw [← hp]
  exact ⟨T.kerᗮ.norm_starProjection_apply_le _, T.kerᗮ.mem_iff_norm_starProjection v |>.symm.trans
    (starProjection_eq_self_iff.symm.trans eq_comm)⟩

/-- **Pseudoinverse on the orthogonal complement of the range.** Suppose $T:V\to W$ is a
linear map of real or complex inner product spaces with $V$ finite-dimensional. If $w$ is
orthogonal to $T(V)$, then $T^\dagger w=0$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
the paragraph following 6.68, p. 221
(https://linear.axler.net/LADR4e.pdf). -/
theorem pseudoinverse_apply_eq_zero_of_mem_orthogonal (T : V →ₗ[𝕜] W) {w : W}
    (hw : w ∈ T.rangeᗮ) : T.pseudoinverse w = 0 := by
  have hz : T.range.orthogonalProjectionOnto w = 0 := by
    change w ∈ T.range.orthogonalProjectionOnto.ker
    rwa [Submodule.ker_orthogonalProjectionOnto]
  simp [pseudoinverse, hz]

/-- **Pseudoinverse on the range.** Let $T:V\to W$ be linear between real or complex inner
product spaces with $V$ finite-dimensional. For $w\in T(V)$ and $v\in V$, $v=T^\dagger w$
if and only if $Tv=w$ and $v\in(\ker T)^\perp$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
the paragraph following 6.68, p. 221
(https://linear.axler.net/LADR4e.pdf). -/
theorem eq_pseudoinverse_of_mem_range_iff (T : V →ₗ[𝕜] W) {w : W} (hw : w ∈ T.range) (v : V) :
    v = T.pseudoinverse w ↔ T v = w ∧ v ∈ T.kerᗮ := by
  constructor
  · rintro rfl
    exact ⟨(LinearMap.congr_fun (comp_pseudoinverse T) w).trans
      (starProjection_eq_self_iff.mpr hw), pseudoinverse_mem T w⟩
  · rintro ⟨rfl, hv⟩
    exact ((LinearMap.congr_fun (pseudoinverse_comp T) v).trans
      (starProjection_eq_self_iff.mpr hv)).symm

section Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Matrix of the pseudoinverse.** Let $T:E\to F$ be a linear map of finite-dimensional real
inner product spaces. In any orthonormal bases of $E$ and $F$, the matrix of $T^\dagger$ in the
reversed pair of bases is the Moore–Penrose inverse of the matrix of $T$ in the original pair.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 6.69(b–c), p. 221
(https://linear.axler.net/LADR4e.pdf), for the two projection identities. The coordinate
comparison is derived here. -/
theorem toMatrix_pseudoinverse (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ F)
    (T : E →ₗ[ℝ] F) : toMatrix c.toBasis b.toBasis T.pseudoinverse =
      (toMatrix b.toBasis c.toBasis T).moorePenrose := by
  apply Matrix.IsMoorePenroseInverse.eq_moorePenrose
  constructor
  · rw [← toMatrix_comp, ← toMatrix_comp]
    apply congrArg (toMatrix b.toBasis c.toBasis)
    ext x
    exact (LinearMap.congr_fun (comp_pseudoinverse T) (T x)).trans
      (starProjection_eq_self_iff.mpr (T.mem_range_self x))
  refine ⟨?_, ?_, ?_⟩
  · rw [← toMatrix_comp, ← toMatrix_comp]
    apply congrArg (toMatrix c.toBasis b.toBasis)
    ext w
    exact (LinearMap.congr_fun (pseudoinverse_comp T) (T.pseudoinverse w)).trans
      (starProjection_eq_self_iff.mpr (pseudoinverse_mem T w))
  · rw [← toMatrix_comp, comp_pseudoinverse]
    exact Matrix.isHermitian_iff_isSymm.mp
      ((isHermitian_toMatrix_iff c).mpr T.range.starProjection_isSymmetric)
  · rw [← toMatrix_comp, pseudoinverse_comp]
    exact Matrix.isHermitian_iff_isSymm.mp
      ((isHermitian_toMatrix_iff b).mpr T.kerᗮ.starProjection_isSymmetric)

end Matrix

end LinearMap
