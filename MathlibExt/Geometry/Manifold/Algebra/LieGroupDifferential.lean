/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Differentials of the group operations and constant rank

This file computes the differentials of the group operations of a Lie group at the identity and
shows that equivariant maps have constant rank.

* At `(1, 1)`, the differential of the multiplication `G × G → G` is `(X, Y) ↦ X + Y`, the
  tangent space of `G × G` at `(1, 1)` being identified with the product of two copies of the
  tangent space of `G` at `1`, as Mathlib does for products. At `1`, the differential of the
  inversion `G → G` is `X ↦ -X`.
* A map `F : M → N` that is equivariant for a transitive action of a group on `M` by `C^1` maps
  and an action of the same group on `N` by `C^1` maps has constant rank: if `F` is differentiable
  at one point, it is differentiable at every point and the ranges of its manifold derivatives at
  any two points have the same dimension (as a cardinal, so this is meaningful also for
  infinite-dimensional models).
* In particular, a group homomorphism between groups with `C^1` multiplication (for instance a
  `C^1` homomorphism of Lie groups) that is differentiable at a point has the same rank there as
  at the identity.

The rank is written out as `Module.rank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap)`.

## Main results

* `mfderiv_mul_one_one_apply`, `mfderiv_inv_one_apply`, `mfderiv_mul_one_one`, `mfderiv_inv_one`:
  the differentials of multiplication and inversion at the identity.
* `Diffeomorph.constSMul`: the action of a group element by `C^n` maps, as a diffeomorphism.
* `rank_range_mfderiv_eq_of_comp_eq`: if `F ∘ θ = φ ∘ F`, where `θ` and `φ` are differentiable
  with invertible derivatives at `p` and `F p`, and `F` is differentiable at both `p` and `θ p`,
  then `F` has the same rank at `p` and at `θ p`.
* `rank_range_mfderiv_eq_of_isPretransitive`: constant rank of equivariant maps.
* `MonoidHom.rank_range_mfderiv_eq`: constant rank of group homomorphisms.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Problem 7-2; Theorem 7.5 and the
  constant-rank part of Theorem 7.25, under weaker hypotheses (maps differentiable at one point,
  groups with `C^1` multiplication, actions of arbitrary groups by `C^1` maps, any nontrivially
  normed field, models with corners allowed, and the rank taken as a cardinal).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'}

section Differentials

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- **The differential of multiplication at the identity.** Let `G` be a group with `C^1`
multiplication on a manifold modelled on `I` (for instance a Lie group). For tangent vectors `X`
and `Y` of `G` at `1`, the differential of the multiplication `G × G → G` at `(1, 1)` sends the
tangent vector `(X, Y)` of `G × G` at `(1, 1)` to `X + Y`. -/
theorem mfderiv_mul_one_one_apply [ContMDiffMul I 1 G] (X Y : TangentSpace I (1 : G)) :
    mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1) (X, Y) = X + Y := by
  set D := mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1)
  have hm : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have h₁ : HasMFDerivAt I (I.prod I) (fun g : G ↦ (g, (1 : G))) 1
      ((ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))).prod 0) :=
    (hasMFDerivAt_id (1 : G)).prodMk (hasMFDerivAt_const (1 : G) (1 : G))
  have h₂ : HasMFDerivAt I (I.prod I) (fun g : G ↦ ((1 : G), g)) 1
      ((0 : TangentSpace I (1 : G) →L[𝕜] TangentSpace I (1 : G)).prod
        (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G)))) :=
    (hasMFDerivAt_const (1 : G) (1 : G)).prodMk (hasMFDerivAt_id (1 : G))
  have k₁ : HasMFDerivAt I I ((fun p : G × G ↦ p.1 * p.2) ∘ (fun g : G ↦ (g, (1 : G)))) 1
      (D.comp ((ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))).prod 0)) :=
    HasMFDerivAt.comp (f := fun g : G ↦ (g, (1 : G))) (1 : G) hm.hasMFDerivAt h₁
  have k₂ : HasMFDerivAt I I ((fun p : G × G ↦ p.1 * p.2) ∘ (fun g : G ↦ ((1 : G), g))) 1
      (D.comp ((0 : TangentSpace I (1 : G) →L[𝕜] TangentSpace I (1 : G)).prod
        (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))))) :=
    HasMFDerivAt.comp (f := fun g : G ↦ ((1 : G), g)) (1 : G) hm.hasMFDerivAt h₂
  have e₁ : (fun p : G × G ↦ p.1 * p.2) ∘ (fun g : G ↦ (g, (1 : G))) = id :=
    funext fun g ↦ mul_one g
  have e₂ : (fun p : G × G ↦ p.1 * p.2) ∘ (fun g : G ↦ ((1 : G), g)) = id :=
    funext fun g ↦ one_mul g
  rw [e₁] at k₁
  rw [e₂] at k₂
  have hX : D (X, 0) = X := congrArg (fun L ↦ L X) (k₁.mfderiv.symm.trans mfderiv_id)
  have hY : D (0, Y) = Y := congrArg (fun L ↦ L Y) (k₂.mfderiv.symm.trans mfderiv_id)
  have hsum : ((X, (0 : TangentSpace I (1 : G))) + ((0 : TangentSpace I (1 : G)), Y) :
      TangentSpace (I.prod I) ((1, 1) : G × G)) =
      ((X, Y) : TangentSpace (I.prod I) ((1, 1) : G × G)) :=
    Prod.ext (add_zero X) (zero_add Y)
  have hdecomp : D (X, Y) = D (X, 0) + D (0, Y) := by
    rw [← hsum]
    exact map_add _ _ _
  rw [hdecomp, hX, hY]
  rfl

/-- **The differential of inversion at the identity.** Let `G` be a `C^1` Lie group modelled on
`I`. For a tangent vector `X` of `G` at `1`, the differential of the inversion `G → G` at `1` sends
`X` to `-X`. -/
theorem mfderiv_inv_one_apply [LieGroup I 1 G] (X : TangentSpace I (1 : G)) :
    mfderiv I I (fun g : G ↦ g⁻¹) 1 X = -X := by
  have hm : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2)
      ((fun g : G ↦ (g, g⁻¹)) (1 : G)) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have hχ : HasMFDerivAt I (I.prod I) (fun g : G ↦ (g, g⁻¹)) 1
      ((ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))).prod
        (mfderiv I I (fun g : G ↦ g⁻¹) (1 : G))) :=
    (hasMFDerivAt_id (1 : G)).prodMk
      ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hcomp : mfderiv I I ((fun p : G × G ↦ p.1 * p.2) ∘ (fun g : G ↦ (g, g⁻¹))) 1 =
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) ((fun g : G ↦ (g, g⁻¹)) (1 : G))).comp
        (mfderiv I (I.prod I) (fun g : G ↦ (g, g⁻¹)) 1) :=
    mfderiv_comp 1 hm hχ.mdifferentiableAt
  have hχ1 : (fun g : G ↦ (g, g⁻¹)) (1 : G) = (1, 1) := by simp
  rw [hχ1] at hcomp
  have hfun : (fun p : G × G ↦ p.1 * p.2) ∘ (fun g : G ↦ (g, g⁻¹)) = fun _ : G ↦ (1 : G) :=
    funext fun g ↦ mul_inv_cancel g
  have h : (mfderiv I I ((fun p : G × G ↦ p.1 * p.2) ∘ (fun g : G ↦ (g, g⁻¹))) 1) X =
      (0 : TangentSpace I (1 : G) →L[𝕜] TangentSpace I (1 : G)) X :=
    congrArg (fun L : TangentSpace I (1 : G) →L[𝕜] TangentSpace I (1 : G) ↦ L X)
      (by rw [hfun]; exact mfderiv_const)
  rw [hcomp, hχ.mfderiv] at h
  have hval : mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1)
      (X, mfderiv I I (fun g : G ↦ g⁻¹) (1 : G) X) = 0 := h
  rw [mfderiv_mul_one_one_apply X
    (mfderiv I I (fun g : G ↦ g⁻¹) (1 : G) X : TangentSpace I (1 : G))] at hval
  exact eq_neg_of_add_eq_zero_right hval

/-- **The differential of multiplication at the identity, unapplied form.** Let `G` be a group
with `C^1` multiplication on a manifold modelled on `I`. The differential of the multiplication
`G × G → G` at `(1, 1)` is the sum map `(X, Y) ↦ X + Y` on the product of two copies of the tangent
space of `G` at `1`. -/
theorem mfderiv_mul_one_one [ContMDiffMul I 1 G] :
    mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1) =
      (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))).coprod
        (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))) := by
  ext ⟨X, Y⟩
  exact mfderiv_mul_one_one_apply X Y

/-- **The differential of inversion at the identity, unapplied form.** Let `G` be a `C^1` Lie
group modelled on `I`. The differential of the inversion `G → G` at `1` is minus the identity of
the tangent space of `G` at `1`. -/
theorem mfderiv_inv_one [LieGroup I 1 G] :
    mfderiv I I (fun g : G ↦ g⁻¹) 1 = -ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G)) := by
  ext X
  exact mfderiv_inv_one_apply X

end Differentials

section ConstantRank

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  [ChartedSpace H' N]

/-- **Intertwined maps have equal ranks at corresponding points.** Let `F : M → N`, `θ : M → M`
and `φ : N → N` satisfy `F ∘ θ = φ ∘ F`, let `p` be a point and `q = θ p`. If `F` is
differentiable at `p` and `q`, `θ` is differentiable at `p` with invertible manifold derivative
and `φ` is differentiable at `F p` with invertible manifold derivative, then the ranges of the
manifold derivatives of `F` at `q` and at `p` have the same dimension. -/
theorem rank_range_mfderiv_eq_of_comp_eq {θ : M → M} {φ : N → N} {F : M → N}
    {p q : M} (hq : θ p = q)
    (hF : MDifferentiableAt I J F p) (hF' : MDifferentiableAt I J F q)
    (hθ : MDifferentiableAt I I θ p) (hθ' : (mfderiv I I θ p).IsInvertible)
    (hφ : MDifferentiableAt J J φ (F p)) (hφ' : (mfderiv J J φ (F p)).IsInvertible)
    (h : F ∘ θ = φ ∘ F) :
    Module.rank 𝕜 (LinearMap.range (mfderiv I J F q).toLinearMap) =
      Module.rank 𝕜 (LinearMap.range (mfderiv I J F p).toLinearMap) := by
  subst hq
  have hkey : (mfderiv I J F (θ p)).comp (mfderiv I I θ p) =
      (mfderiv J J φ (F p)).comp (mfderiv I J F p) := by
    rw [← mfderiv_comp p hF' hθ, ← mfderiv_comp p hφ hF, h]
  obtain ⟨A, hA⟩ := hθ'
  obtain ⟨B, hB⟩ := hφ'
  have h₁ : LinearMap.range ((mfderiv I J F (θ p)).comp (mfderiv I I θ p)).toLinearMap =
      LinearMap.range (mfderiv I J F (θ p)).toLinearMap := by
    rw [← hA]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr A.surjective)
  have h₂ : LinearMap.range ((mfderiv J J φ (F p)).comp (mfderiv I J F p)).toLinearMap =
      (LinearMap.range (mfderiv I J F p).toLinearMap).map B.toLinearEquiv.toLinearMap := by
    rw [← hB]
    exact LinearMap.range_comp _ _
  calc Module.rank 𝕜 (LinearMap.range (mfderiv I J F (θ p)).toLinearMap)
      = Module.rank 𝕜
          (LinearMap.range ((mfderiv I J F (θ p)).comp (mfderiv I I θ p)).toLinearMap) := by
        rw [h₁]
    _ = Module.rank 𝕜
          (LinearMap.range ((mfderiv J J φ (F p)).comp (mfderiv I J F p)).toLinearMap) :=
        congrArg (fun L : TangentSpace I p →L[𝕜] TangentSpace J (F (θ p)) ↦
          Module.rank 𝕜 (LinearMap.range L.toLinearMap)) hkey
    _ = Module.rank 𝕜 (LinearMap.range (mfderiv I J F p).toLinearMap) := by
        rw [h₂, LinearEquiv.rank_map_eq]

variable (I) in
/-- If each element of a group `Γ` acts on `M` by a `C^n` map, the action of `g : Γ` is a `C^n`
diffeomorphism of `M`, with inverse the action of `g⁻¹`. -/
def Diffeomorph.constSMul {Γ : Type*} [Group Γ] [MulAction Γ M] (n : ℕ∞ω)
    [ContMDiffConstSMul I n Γ M] (g : Γ) : M ≃ₘ^n⟮I, I⟯ M where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := contMDiff_const_smul g
  contMDiff_invFun := contMDiff_const_smul g⁻¹

@[simp]
theorem Diffeomorph.constSMul_apply {Γ : Type*} [Group Γ] [MulAction Γ M] {n : ℕ∞ω}
    [ContMDiffConstSMul I n Γ M] (g : Γ) (x : M) : Diffeomorph.constSMul I n g x = g • x :=
  rfl

@[simp]
theorem Diffeomorph.constSMul_symm_apply {Γ : Type*} [Group Γ] [MulAction Γ M] {n : ℕ∞ω}
    [ContMDiffConstSMul I n Γ M] (g : Γ) (x : M) :
    (Diffeomorph.constSMul I n g).symm x = g⁻¹ • x :=
  rfl

/-- **Equivariant maps have constant rank.** Let a group `Γ` act on spaces `M` and `N` with charts
modelled on `I` and `J`, by `C^1` maps (each map `x ↦ g • x` is `C^1`), the action on `M` being
transitive. If `F : M → N` is equivariant (`F (g • x) = g • F x` for all `g` and `x`) and
differentiable at a point `p`, then for every point `q` the ranges of the manifold derivatives of
`F` at `p` and at `q` have the same dimension. -/
theorem rank_range_mfderiv_eq_of_isPretransitive {Γ : Type*} [Group Γ] [MulAction Γ M]
    [MulAction Γ N] [MulAction.IsPretransitive Γ M] [ContMDiffConstSMul I 1 Γ M]
    [ContMDiffConstSMul J 1 Γ N] {F : M → N} (hFeq : ∀ (g : Γ) (x : M), F (g • x) = g • F x)
    {p : M} (hp : MDifferentiableAt I J F p) (q : M) :
    Module.rank 𝕜 (LinearMap.range (mfderiv I J F p).toLinearMap) =
      Module.rank 𝕜 (LinearMap.range (mfderiv I J F q).toLinearMap) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ p q
  let θ := Diffeomorph.constSMul I 1 (M := M) g
  let φ := Diffeomorph.constSMul J 1 (M := N) g
  have hθ : MDifferentiableAt I I θ p := θ.contMDiff.mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt J J φ (F p) := φ.contMDiff.mdifferentiableAt one_ne_zero
  -- Differentiability at `g • p`: near it, `F = φ ∘ F ∘ θ⁻¹`.
  have hq : MDifferentiableAt I J F (g • p) := by
    have hF : F = φ ∘ F ∘ θ.symm := funext fun x ↦ by
      simp only [Function.comp_apply, θ, φ, Diffeomorph.constSMul_apply,
        Diffeomorph.constSMul_symm_apply, ← hFeq, smul_inv_smul]
    have hθ' : MDifferentiableAt I I θ.symm (g • p) :=
      θ.symm.contMDiff.mdifferentiableAt one_ne_zero
    have hp' : MDifferentiableAt I J F (θ.symm (g • p)) := by
      simpa [θ] using hp
    have hφ' : MDifferentiableAt J J φ (F (θ.symm (g • p))) := by
      simpa [θ] using hφ
    rw [hF]
    exact hφ'.comp (g • p) (hp'.comp (g • p) hθ')
  exact (rank_range_mfderiv_eq_of_comp_eq (θ := θ) (φ := φ) rfl hp hq hθ
    ((θ.isLocalDiffeomorph p).isInvertible_mfderiv one_ne_zero) hφ
    ((φ.isLocalDiffeomorph (F p)).isInvertible_mfderiv one_ne_zero)
    (funext fun x ↦ hFeq g x)).symm

/-- **Group homomorphisms have constant rank.** Let `G` and `G'` be groups with `C^1`
multiplication on manifolds modelled on `I` and `J` (for instance `C^1` Lie groups), and let
`f : G →* G'` be a homomorphism. If `f` is differentiable at a point `g`, then the range of its
manifold derivative at `g` has the same dimension as at the identity. -/
theorem MonoidHom.rank_range_mfderiv_eq {G G' : Type*} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [ContMDiffMul I 1 G] [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    [ContMDiffMul J 1 G'] (f : G →* G') {g : G} (hg : MDifferentiableAt I J f g) :
    Module.rank 𝕜 (LinearMap.range (mfderiv I J f g).toLinearMap) =
      Module.rank 𝕜 (LinearMap.range (mfderiv I J f 1).toLinearMap) := by
  let θ := Diffeomorph.smul (M := G) I I 1 g
  let φ := Diffeomorph.smul (M := G') J J 1 (f g)
  have hθ : MDifferentiableAt I I θ 1 := θ.contMDiff.mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt J J φ (f 1) := φ.contMDiff.mdifferentiableAt one_ne_zero
  -- Differentiability at `1`: `f x = (f g)⁻¹ * f (g * x)`.
  have h1 : MDifferentiableAt I J f 1 := by
    have hf : (f : G → G') = fun x ↦ (f g)⁻¹ * f (g * x) := funext fun x ↦ by
      rw [map_mul, inv_mul_cancel_left]
    have hL : MDifferentiableAt I I (fun x : G ↦ g * x) 1 :=
      (contMDiff_mul_left (I := I) (n := 1)).mdifferentiableAt one_ne_zero
    have hg' : MDifferentiableAt I J f (g * 1) := by rwa [mul_one]
    have hL' : MDifferentiableAt J J (fun y : G' ↦ (f g)⁻¹ * y) (f (g * 1)) :=
      (contMDiff_mul_left (I := J) (n := 1)).mdifferentiableAt one_ne_zero
    rw [hf]
    exact hL'.comp 1 (hg'.comp 1 hL)
  exact rank_range_mfderiv_eq_of_comp_eq (θ := θ) (φ := φ) (mul_one g) h1 hg hθ
    ((θ.isLocalDiffeomorph 1).isInvertible_mfderiv one_ne_zero) hφ
    ((φ.isLocalDiffeomorph (f 1)).isInvertible_mfderiv one_ne_zero)
    (funext fun x ↦ map_mul f g x)

end ConstantRank
