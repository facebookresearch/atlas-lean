/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Weak and strong duality for conic programs -/

namespace MathlibExt.Analysis.Convex.ConicDuality

open Set
open scoped InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem exists_conic_multiplier (K : ProperCone ℝ E) (A : E →ₗ[ℝ] F)
    (b : F) (c : E) (v : ℝ) (x₀ : E) (hx₀ : x₀ ∈ interior (K : Set E)) (hb : A x₀ = b)
    (hv : ∀ x ∈ K, A x = b → v ≤ ⟪c, x⟫_ℝ) :
    ∃ y : F, c - A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧ v ≤ ⟪b, y⟫_ℝ := by
  -- Work in the actual range of the constraint map so the strict epigraph image is open.
  let R := LinearMap.range A
  let bR : R := ⟨b, x₀, hb⟩
  let L : E × ℝ →ₗ[ℝ] R × ℝ :=
    (A.rangeRestrict.comp (LinearMap.fst ℝ E ℝ)).prod
      (((innerSL ℝ c).toLinearMap.comp (LinearMap.fst ℝ E ℝ)) + LinearMap.snd ℝ E ℝ)
  have hL (x : E) (s : ℝ) : L (x, s) = (A.rangeRestrict x, ⟪c, x⟫_ℝ + s) := rfl
  have hsurj : Function.Surjective L := by
    rintro ⟨a, t⟩
    obtain ⟨x, hx⟩ := A.surjective_rangeRestrict a
    exact ⟨(x, t - ⟪c, x⟫_ℝ), by rw [hL, hx, add_sub_cancel]⟩
  let D : Set (E × ℝ) := (K : Set E) ×ˢ Ici 0
  have hD : Convex ℝ D := K.convex.prod (convex_Ici 0)
  have hDint : interior D = interior (K : Set E) ×ˢ Ioi 0 := by
    simp [D, interior_prod_eq]
  let O : Set (R × ℝ) := L '' interior D
  have hnot : (bR, v) ∉ O := by
    rintro ⟨⟨x, s⟩, hxs, heq⟩
    rw [hL] at heq
    have hAx : A x = b := congrArg (fun p : R × ℝ ↦ (p.1 : F)) heq
    rw [hDint] at hxs
    have hvx := hv x (interior_subset hxs.1) hAx
    have hs : 0 < s := hxs.2
    have ht : ⟪c, x⟫_ℝ + s = v := congrArg Prod.snd heq
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open (hD.interior.linear_image L)
    (L.isOpenMap_of_finiteDimensional hsurj _ isOpen_interior) hnot
  -- By continuity the weak inequality holds on the whole domain, even at boundary points.
  have hx₀' : (x₀, (1 : ℝ)) ∈ interior D := by
    rw [hDint]
    exact ⟨hx₀, zero_lt_one⟩
  have hsep (x : E) (hx : x ∈ K) : f (bR, v) ≤ f (L (x, 0)) := by
    have hclosed : IsClosed {p : E × ℝ | f (bR, v) ≤ f (L p)} :=
      isClosed_le continuous_const (f.continuous.comp L.toContinuousLinearMap.continuous)
    have hsub : interior D ⊆ {p : E × ℝ | f (bR, v) ≤ f (L p)} :=
      fun p hp ↦ (hf _ (mem_image_of_mem L hp)).le
    apply closure_minimal hsub hclosed
    rw [hD.closure_interior_eq_closure_of_nonempty_interior ⟨_, hx₀'⟩]
    exact subset_closure (show (x, (0 : ℝ)) ∈ D from ⟨hx, le_rfl⟩)
  let m := f (0, 1)
  let u := (InnerProductSpace.toDual ℝ R).symm (f.comp (ContinuousLinearMap.inl ℝ R ℝ))
  have hsplit (a : R) (t : ℝ) : f (a, t) = ⟪(a : F), (u : F)⟫_ℝ + t * m := by
    have hu : f (a, 0) = ⟪(a : F), (u : F)⟫_ℝ := by
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (x := a)
        (y := f.comp (ContinuousLinearMap.inl ℝ R ℝ))).symm
    calc
      f (a, t) = f ((a, 0) + t • (0, 1)) := by simp
      _ = ⟪(a : F), (u : F)⟫_ℝ + t * m := by rw [map_add, map_smul, hu]; rfl
  have hm : 0 < m := by
    have hs := hf _ (mem_image_of_mem L hx₀')
    rw [hL, hsplit, hsplit] at hs
    change ⟪b, (u : F)⟫_ℝ + v * m < ⟪A x₀, (u : F)⟫_ℝ + (⟪c, x₀⟫_ℝ + 1) * m at hs
    rw [hb, add_lt_add_iff_left] at hs
    have hgap : 0 < ⟪c, x₀⟫_ℝ + 1 - v := by linarith [hv x₀ (interior_subset hx₀) hb]
    apply pos_of_mul_pos_left _ hgap.le
    linarith only [hs]
  have hbound (x : E) (hx : x ∈ K) :
      ⟪b, (u : F)⟫_ℝ + v * m ≤ ⟪A x, (u : F)⟫_ℝ + ⟪c, x⟫_ℝ * m := by
    have h := hsep x hx
    rw [hL, hsplit, hsplit, add_zero] at h
    exact h
  have hzero : ⟪b, (u : F)⟫_ℝ + v * m ≤ 0 := by simpa using hbound 0 K.zero_mem
  -- Homogeneity upgrades the affine bound to a nonnegative linear functional on the cone.
  have hnonneg (x : E) (hx : x ∈ K) : 0 ≤ ⟪A x, (u : F)⟫_ℝ + ⟪c, x⟫_ℝ * m := by
    by_contra! hneg
    let r := (⟪b, (u : F)⟫_ℝ + v * m - 1) / (⟪A x, (u : F)⟫_ℝ + ⟪c, x⟫_ℝ * m)
    have hr : 0 ≤ r := div_nonneg_of_nonpos (by linarith) hneg.le
    have h := hbound (r • x) (K.smul_mem hx hr)
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, mul_assoc, ← mul_add] at h
    dsimp only [r] at h
    rw [div_mul_cancel₀ _ hneg.ne] at h
    linarith
  let y : F := (-m⁻¹) • (u : F)
  have hyInner (a : F) : ⟪a, y⟫_ℝ = -⟪a, (u : F)⟫_ℝ / m := by
    simp [y, real_inner_smul_right, div_eq_mul_inv, mul_comm]
  refine ⟨y, ProperCone.mem_innerDual.mpr (fun x hx ↦ ?_), ?_⟩
  · rw [inner_sub_right, A.adjoint_inner_right, real_inner_comm c x, sub_nonneg, hyInner]
    exact (div_le_iff₀ hm).2 (by linarith [hnonneg x hx])
  · rw [hyInner]
    exact (le_div_iff₀ hm).2 (by linarith)

/-- For the standard-form cone program in finite-dimensional real inner-product spaces,
minimizing `⟪c, x⟫` subject to `x ∈ K` and `A x = b`, every primal feasible point has
objective at least `⟪b, y⟫` for every dual feasible `y`. Dual feasibility means that
`c - A.adjoint y` belongs to the dual cone, whose members have nonnegative inner product
with all points of `K`. If an equality-feasible point lies in the interior of `K` and the
primal infimum is the real number `v`, then `v` is the greatest attained dual objective.
No primal minimizer or rank condition on `A` is assumed.

Here Mathlib's `ProperCone` is a closed convex cone containing zero. It need not be salient
(it may contain a line) or have nonempty interior. Boyd and Vandenberghe,
[*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), §2.4.1,
p. 43, call a cone pointed when it contains no line. Their §5.9.1 and Example 5.12,
pp. 264–266, give the standard-form dual and the Slater condition in their proper-cone
setting. This declaration states the result for closed convex cones containing zero. -/
public theorem conic_weak_and_strong_duality {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (K : ProperCone ℝ E) (A : E →ₗ[ℝ] F) (b : F) (c : E) :
    let primal : Set E := {x | x ∈ K ∧ A x = b}
    let dual : Set F := {y | c - A.adjoint y ∈ ProperCone.innerDual (K : Set E)}
    (∀ x ∈ primal, ∀ y ∈ dual, ⟪b, y⟫_ℝ ≤ ⟪c, x⟫_ℝ) ∧
      (∀ v : ℝ, IsGLB ((fun x : E => ⟪c, x⟫_ℝ) '' primal) v →
        (∃ x ∈ interior (K : Set E), A x = b) →
        IsGreatest ((fun y : F => ⟪b, y⟫_ℝ) '' dual) v) := by
  have hweak (x : E) (hx : x ∈ K ∧ A x = b) (y : F)
      (hy : c - A.adjoint y ∈ ProperCone.innerDual (K : Set E)) : ⟪b, y⟫_ℝ ≤ ⟪c, x⟫_ℝ := by
    have h := ProperCone.mem_innerDual.mp hy hx.1
    rwa [inner_sub_right, A.adjoint_inner_right, hx.2, sub_nonneg, real_inner_comm c x] at h
  refine ⟨hweak, ?_⟩
  rintro v hv ⟨x₀, hx₀, hb⟩
  have hv' (x : E) (hx : x ∈ K) (hAx : A x = b) : v ≤ ⟪c, x⟫_ℝ :=
    hv.1 ⟨x, ⟨hx, hAx⟩, rfl⟩
  obtain ⟨y, hy, hvy⟩ := exists_conic_multiplier K A b c v x₀ hx₀ hb hv'
  have hupper (z : F) (hz : c - A.adjoint z ∈ ProperCone.innerDual (K : Set E)) :
      ⟪b, z⟫_ℝ ≤ v := hv.2 (by rintro _ ⟨x, hx, rfl⟩; exact hweak x hx z hz)
  exact ⟨⟨y, hy, le_antisymm (hupper y hy) hvy⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact hupper z hz⟩

end MathlibExt.Analysis.Convex.ConicDuality

namespace WantedExt.Analysis.ConicDualityWanted

@[deprecated (since := "2026-12-03")]
public alias conic_weak_and_strong_duality :=
  MathlibExt.Analysis.Convex.ConicDuality.conic_weak_and_strong_duality

end WantedExt.Analysis.ConicDualityWanted
