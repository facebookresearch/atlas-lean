/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Pseudoinverse from a finite singular value expansion

Given a singular value decomposition with no zero terms, the reciprocal expansion computes the
unique vector orthogonal to the kernel whose residual is orthogonal to the range.
-/

@[expose] public section

namespace LinearMap

/-- **Pseudoinverse from a singular value expansion.** Suppose $T:E\to F$ admits the finite
expansion $Tv=\sum_i s_i\langle e_i,v\rangle f_i$ using orthonormal families $(e_i)$ and $(f_i)$
and positive real coefficients $s_i$. The inner product is linear in the second argument.
For $w\in F$, a vector $x\in E$ lies in $(\ker T)^\perp$ and has residual $w-Tx$ orthogonal
to the range of $T$ if and only if $x=\sum_i s_i^{-1}\langle f_i,w\rangle e_i$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §7E, 7.75,
equations 7.76 and 7.78, p. 275 (https://linear.axler.net/LADR4e.pdf), for nonzero
finite-dimensional real or complex spaces (chapter assumptions, p. 227). Arbitrary ambient
dimensions, including zero, with a given finite expansion are derived here.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §6C, definition 6.68,
p. 221 (https://linear.axler.net/LADR4e.pdf), for the pseudoinverse $T^\dagger$. That, for
finite-dimensional $E$, the two conditions above say exactly $x=T^\dagger w$ is derived here. -/
theorem pseudoinverse_singular_expansion_iff {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [Fintype ι] (T : E →ₗ[𝕜] F) {s : ι → ℝ} (hs : ∀ i, 0 < s i) {e : ι → E} {f : ι → F}
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f)
    (hT : ∀ v, T v = ∑ i, ((s i : 𝕜) * inner 𝕜 (e i) v) • f i) (w : F) (x : E) :
    (x ∈ T.kerᗮ ∧ w - T x ∈ T.rangeᗮ) ↔
      x = ∑ i, (inner 𝕜 (f i) w / (s i : 𝕜)) • e i := by
  let q := ∑ i, (inner 𝕜 (f i) w / (s i : 𝕜)) • e i
  have hne (i : ι) : (s i : 𝕜) ≠ 0 := by exact_mod_cast (hs i).ne'
  have hcoord (v : E) (i : ι) : inner 𝕜 (f i) (T v) = (s i : 𝕜) * inner 𝕜 (e i) v := by
    rw [hT v, hf.inner_right_fintype]
  have hqker : q ∈ T.kerᗮ := by
    apply (T.ker.mem_orthogonal' _).mpr
    intro v hv
    have hz (i : ι) : inner 𝕜 (e i) v = 0 := by
      have hc := hcoord v i
      rw [LinearMap.mem_ker.mp hv, inner_zero_right] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left (hne i)
    simp [q, sum_inner, inner_smul_left, hz]
  have hqrange : w - T q ∈ T.rangeᗮ := by
    intro y hy
    obtain ⟨v, rfl⟩ := hy
    have hz (i : ι) : inner 𝕜 (f i) (w - T q) = 0 := by
      rw [inner_sub_right, hcoord, he.inner_right_fintype]
      field_simp [hne i]
      simp
    rw [hT v, sum_inner]
    simp [inner_smul_left, hz]
  refine ⟨fun ⟨hx, hw⟩ ↦ ?_, fun h ↦ h ▸ ⟨hqker, hqrange⟩⟩
  have horth : T (x - q) ∈ T.rangeᗮ := by
    simpa only [map_sub, sub_sub_sub_cancel_left] using T.rangeᗮ.sub_mem hqrange hw
  have hzero : T (x - q) = 0 := T.range.orthogonal_disjoint.le_bot ⟨T.mem_range_self _, horth⟩
  exact sub_eq_zero.mp (T.ker.orthogonal_disjoint.le_bot ⟨hzero, T.kerᗮ.sub_mem hx hqker⟩)

end LinearMap
