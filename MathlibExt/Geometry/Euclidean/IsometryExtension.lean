/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Distance-preserving maps on spanning sets extend to isometries

Let `E` and `F` be finite-dimensional real inner product spaces of the same dimension. This file
proves that a map `φ : E → F` preserving distances between points of a set `s` whose affine span is
`E` agrees on `s` with a unique affine isometry `E ≃ᵃⁱ[ℝ] F`
(`AffineIsometryEquiv.existsUnique_eqOn_of_affineSpan_eq_top`). By the Mazur–Ulam theorem, it is
also unique among all bijective isometries (`IsometryEquiv.existsUnique_eqOn_of_affineSpan_eq_top`).
Both apply to nonempty open sets (`AffineIsometryEquiv.existsUnique_eqOn_of_isOpen`,
`IsometryEquiv.existsUnique_eqOn_of_isOpen`).

The extension sends `x` to `φ x₀ + L (x - x₀)` for a point `x₀ ∈ s`, where `L` is the linear map
sending a basis of `E` made of vectors `p - x₀`, `p ∈ s`, to the vectors `φ p - φ x₀`. By
polarization, `φ` preserves the inner products of differences from `x₀`, so `L` preserves inner
products, and `φ y - φ x₀` and `L (y - x₀)` have the same inner products with a basis of `F`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, Chapter 8, §8.4 and §8.5 (exercises, Euclidean case).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Module Set

open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- If `φ` preserves the three distances between `x₀`, `x` and `y`, then
`⟪φ x - φ x₀, φ y - φ x₀⟫ = ⟪x - x₀, y - x₀⟫`, as both sides are expressed through these distances
by the polarization identity. -/
theorem inner_sub_sub_eq_of_dist_eq {φ : E → F} {x₀ x y : E}
    (h₀ : dist (φ x) (φ x₀) = dist x x₀) (h₁ : dist (φ y) (φ x₀) = dist y x₀)
    (h₂ : dist (φ x) (φ y) = dist x y) :
    ⟪φ x - φ x₀, φ y - φ x₀⟫ = ⟪x - x₀, y - x₀⟫ := by
  have e₁ : ‖(φ x - φ x₀) - (φ y - φ x₀)‖ = ‖(x - x₀) - (y - x₀)‖ := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, h₂]
  rw [dist_eq_norm, dist_eq_norm] at h₀ h₁
  have p₁ := norm_sub_sq_real (φ x - φ x₀) (φ y - φ x₀)
  have p₂ := norm_sub_sq_real (x - x₀) (y - x₀)
  rw [e₁, h₀, h₁] at p₁
  linarith

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace AffineIsometryEquiv

/-- **Distance-preserving maps on spanning sets extend to isometries.** Let `E` and `F` be
finite-dimensional real inner product spaces of the same dimension. A map `φ : E → F` preserving
the distances between the points of a set `s` whose affine span is `E` agrees on `s` with a
unique affine isometry `E ≃ᵃⁱ[ℝ] F`. -/
theorem existsUnique_eqOn_of_affineSpan_eq_top (hEF : finrank ℝ E = finrank ℝ F) {s : Set E}
    (hs : affineSpan ℝ s = ⊤) {φ : E → F}
    (hφ : ∀ x ∈ s, ∀ y ∈ s, dist (φ x) (φ y) = dist x y) :
    ∃! e : E ≃ᵃⁱ[ℝ] F, EqOn e φ s := by
  classical
  obtain ⟨x₀, hx₀⟩ : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, AffineSubspace.span_empty] at hs
    exact (AffineSubspace.bot_ne_top ℝ E E) hs
  -- A basis of `E` made of vectors `p - x₀` with `p ∈ s`.
  have hspan : Submodule.span ℝ ((· -ᵥ x₀) '' s) = ⊤ := by
    rw [← vectorSpan_eq_span_vsub_set_right ℝ hx₀, ← direction_affineSpan, hs,
      AffineSubspace.direction_top]
  obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent ℝ ((· -ᵥ x₀) '' s)
  let b : Basis t ℝ E := Basis.mk hli (by rw [Subtype.range_coe, htspan, hspan])
  have hb (v : t) : b v = v := Basis.mk_apply _ _ _
  have hp (v : t) : ∃ p ∈ s, p - x₀ = v := by
    obtain ⟨p, hp, hpv⟩ := hts v.2
    exact ⟨p, hp, hpv⟩
  choose p hps hpv using hp
  -- The linear map sending `p v - x₀` to `φ (p v) - φ x₀`.
  let L : E →ₗ[ℝ] F := b.constr ℝ fun v ↦ φ (p v) - φ x₀
  have hLb (v : t) : L (b v) = φ (p v) - φ x₀ := b.constr_basis ℝ _ v
  have hpol {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
      ⟪φ x - φ x₀, φ y - φ x₀⟫ = ⟪x - x₀, y - x₀⟫ :=
    inner_sub_sub_eq_of_dist_eq (hφ x hx x₀ hx₀) (hφ y hy x₀ hx₀) (hφ x hx y hy)
  have hL (x y : E) : ⟪L x, L y⟫ = ⟪x, y⟫ := by
    have h : (innerₗ F).compl₁₂ L L = innerₗ E := by
      refine LinearMap.ext_basis b b fun v w ↦ ?_
      change ⟪L (b v), L (b w)⟫ = ⟪b v, b w⟫
      rw [hLb, hLb, hpol (hps v) (hps w), hpv, hpv, hb, hb]
    exact LinearMap.congr_fun₂ h x y
  let Le : E ≃ₗᵢ[ℝ] F := (L.isometryOfInner hL).toLinearIsometryEquiv hEF
  have hLe (x : E) : Le x = L x := rfl
  let e : E ≃ᵃⁱ[ℝ] F := (AffineIsometryEquiv.constVAdd ℝ E (-x₀)).trans
    (Le.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ F (φ x₀)))
  have he (x : E) : e x = φ x₀ + L (x - x₀) := by
    change φ x₀ + Le (-x₀ + x) = _
    rw [hLe, neg_add_eq_sub]
  -- `φ y - φ x₀` and `L (y - x₀)` have the same inner products with the basis `L ∘ b` of `F`.
  have hagree (y : E) (hy : y ∈ s) : φ y = φ x₀ + L (y - x₀) := by
    rw [← sub_eq_iff_eq_add']
    set z := L (y - x₀) - (φ y - φ x₀)
    have hz : (innerₛₗ ℝ z) ∘ₗ L = 0 := by
      refine b.ext fun v ↦ ?_
      change ⟪z, L (b v)⟫ = 0
      have h1 : ⟪L (y - x₀), L (b v)⟫ = ⟪y - x₀, b v⟫ := hL _ _
      have h2 : ⟪φ y - φ x₀, L (b v)⟫ = ⟪y - x₀, b v⟫ := by
        rw [hLb, hpol hy (hps v), hpv, hb]
      rw [inner_sub_left, h1, h2, sub_self]
    have hzz : ⟪z, z⟫ = 0 := by
      have h := LinearMap.congr_fun hz (Le.symm z)
      rwa [LinearMap.comp_apply, ← hLe, LinearIsometryEquiv.apply_symm_apply] at h
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 hzz)).symm
  refine ⟨e, fun y hy ↦ ?_, fun e' he' ↦ ?_⟩
  · rw [he, hagree y hy]
  · refine AffineIsometryEquiv.toAffineEquiv_injective (AffineEquiv.ext_on hs _ _ fun y hy ↦ ?_)
    change e' y = e y
    rw [he' hy, he, hagree y hy]

/-- A map between finite-dimensional real inner product spaces of the same dimension preserving
the distances between the points of a nonempty open set `U` agrees on `U` with a unique affine
isometry. -/
theorem existsUnique_eqOn_of_isOpen (hEF : finrank ℝ E = finrank ℝ F) {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) {φ : E → F}
    (hφ : ∀ x ∈ U, ∀ y ∈ U, dist (φ x) (φ y) = dist x y) :
    ∃! e : E ≃ᵃⁱ[ℝ] F, EqOn e φ U :=
  existsUnique_eqOn_of_affineSpan_eq_top hEF (hU.affineSpan_eq_top hne) hφ

end AffineIsometryEquiv

namespace IsometryEquiv

/-- Let `E` and `F` be finite-dimensional real inner product spaces of the same dimension. A map
`φ : E → F` preserving the distances between the points of a set `s` whose affine span is `E`
agrees on `s` with a unique bijective isometry `E ≃ᵢ F`. -/
theorem existsUnique_eqOn_of_affineSpan_eq_top (hEF : finrank ℝ E = finrank ℝ F) {s : Set E}
    (hs : affineSpan ℝ s = ⊤) {φ : E → F}
    (hφ : ∀ x ∈ s, ∀ y ∈ s, dist (φ x) (φ y) = dist x y) :
    ∃! e : E ≃ᵢ F, EqOn e φ s := by
  obtain ⟨e, he, -⟩ := AffineIsometryEquiv.existsUnique_eqOn_of_affineSpan_eq_top hEF hs hφ
  refine ⟨e.toIsometryEquiv, he, fun e' he' ↦ ?_⟩
  -- By the Mazur–Ulam theorem, `e'` is affine, so it agrees with `e` everywhere.
  have h : e'.toRealAffineIsometryEquiv = e :=
    AffineIsometryEquiv.toAffineEquiv_injective (AffineEquiv.ext_on hs _ _ fun y hy ↦
      (he' hy).trans (he hy).symm)
  ext x
  change e' x = e x
  rw [← h]
  rfl

/-- A map between finite-dimensional real inner product spaces of the same dimension preserving
the distances between the points of a nonempty open set `U` agrees on `U` with a unique bijective
isometry. -/
theorem existsUnique_eqOn_of_isOpen (hEF : finrank ℝ E = finrank ℝ F) {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) {φ : E → F}
    (hφ : ∀ x ∈ U, ∀ y ∈ U, dist (φ x) (φ y) = dist x y) :
    ∃! e : E ≃ᵢ F, EqOn e φ U :=
  existsUnique_eqOn_of_affineSpan_eq_top hEF (hU.affineSpan_eq_top hne) hφ

end IsometryEquiv
