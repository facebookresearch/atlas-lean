/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTransport

/-!
# Conjugating a Weierstrass curve and its points by a field isomorphism

Let `σ : F ≃+* F'` be an isomorphism of fields and `W` a Weierstrass curve over `F`, and let
`W^σ = W.map σ` be the curve obtained by applying `σ` to the coefficients.

* `WeierstrassCurve.mapPoint_surjective`, `WeierstrassCurve.mapPoint_bijective`: the group
  homomorphism `P ↦ P^σ`, `(x, y) ↦ (σ x, σ y)` (`WeierstrassCurve.mapPoint`), from the nonsingular
  points of `W` over `F` to those of `W^σ` over `F'` is bijective. It is injective for any ring
  homomorphism of fields (`WeierstrassCurve.mapPoint_injective`); for an isomorphism, a nonsingular
  point `(x, y)` of `W^σ` is the image of `(σ⁻¹ x, σ⁻¹ y)`, a nonsingular point of
  `(W^σ)^{σ⁻¹} = W`.
* `WeierstrassCurve.mapPointEquiv`: the resulting isomorphism of groups.
* `WeierstrassCurve.isElliptic_map_and_j_map_and_mapPoint_bijective`: for an elliptic curve `W`,
  `W^σ` is elliptic (Mathlib's `WeierstrassCurve.instIsEllipticMap`), `j(W^σ) = σ(j(W))`
  (Mathlib's `WeierstrassCurve.map_j`), and `P ↦ P^σ` is bijective.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 20, proof of
  Theorem 20.12, p. 6 (cited as stated): the conjugate curve `E^σ` for `σ ∈ Gal(Q̄/Q)` and a short
  Weierstrass equation, and `j(E^σ) = j(E)^σ`.
* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Chapter 12, p. 124
  (cited as stated), for an automorphism `σ` of `ℂ`: "Clearly `j(σE) = σ j(E)`."

Neither source states the action on points; that clause is the coordinatewise statement proved
here.
-/

@[expose] public section

namespace WeierstrassCurve

variable {F F' : Type*} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']

/-- **Conjugating points by a field isomorphism is surjective.** For a Weierstrass curve `W` over
a field `F` and a field isomorphism `σ : F ≃+* F'`, every nonsingular point of `W^σ = W.map σ`
over `F'` is `P^σ` for a nonsingular point `P` of `W` over `F` (`WeierstrassCurve.mapPoint`): the
point at infinity is the image of the point at infinity, and `(x, y)` is the image of
`(σ⁻¹ x, σ⁻¹ y)`. -/
theorem mapPoint_surjective (W : WeierstrassCurve F) (σ : F ≃+* F') :
    Function.Surjective (mapPoint (σ : F →+* F') (W₀ := W)) := by
  have hW : (W.map (σ : F →+* F')).toAffine.map (σ.symm : F' →+* F) = W.toAffine := by
    change ((W.map (σ : F →+* F')).map (σ.symm : F' →+* F)).toAffine = W.toAffine
    rw [map_map, RingEquiv.symm_comp, map_id]
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, map_zero _⟩
  · have h' : W.toAffine.Nonsingular (σ.symm x) (σ.symm y) := by
      have := ((W.map (σ : F →+* F')).toAffine.map_nonsingular (σ.symm : F' →+* F).injective
        x y).mpr h
      rw [hW] at this
      exact this
    refine ⟨.some _ _ h', ?_⟩
    rw [mapPoint_some]
    simp

/-- **Conjugating points by a field isomorphism is bijective.** For a Weierstrass curve `W` over
a field `F` and a field isomorphism `σ : F ≃+* F'`, the group homomorphism `P ↦ P^σ` from the
group of nonsingular points of `W` over `F` to that of `W^σ = W.map σ` over `F'`
(`WeierstrassCurve.mapPoint`) is bijective. -/
theorem mapPoint_bijective (W : WeierstrassCurve F) (σ : F ≃+* F') :
    Function.Bijective (mapPoint (σ : F →+* F') (W₀ := W)) :=
  ⟨mapPoint_injective _, mapPoint_surjective W σ⟩

/-- **Points of a Weierstrass curve and of its conjugate.** For a Weierstrass curve `W` over a
field `F` and a field isomorphism `σ : F ≃+* F'`, the isomorphism of groups `P ↦ P^σ` from the
group of nonsingular points of `W` over `F` to that of `W^σ = W.map σ` over `F'`, sending `(x, y)`
to `(σ x, σ y)` (`WeierstrassCurve.mapPoint`). -/
noncomputable def mapPointEquiv (W : WeierstrassCurve F) (σ : F ≃+* F') :
    W.toAffine.Point ≃+ (W.map (σ : F →+* F')).toAffine.Point :=
  AddEquiv.ofBijective (mapPoint (σ : F →+* F') (W₀ := W)) (mapPoint_bijective W σ)

@[simp]
theorem mapPointEquiv_apply (W : WeierstrassCurve F) (σ : F ≃+* F') (P : W.toAffine.Point) :
    mapPointEquiv W σ P = mapPoint (σ : F →+* F') P :=
  rfl

/-- **Conjugating an elliptic curve and its points by a field isomorphism.** Let `σ : F ≃+* F'`
be an isomorphism of fields and `W` an elliptic curve over `F`, and let `W^σ = W.map σ` be the
curve obtained by applying `σ` to the coefficients of `W`. Then `W^σ` is an elliptic curve, its
`j`-invariant is `σ(j(W))`, and the group homomorphism `P ↦ P^σ` from the points of `W` over `F`
to those of `W^σ` over `F'`, sending `(x, y)` to `(σ x, σ y)` and the point at infinity to the
point at infinity (`WeierstrassCurve.mapPoint`), is bijective. -/
theorem isElliptic_map_and_j_map_and_mapPoint_bijective (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : F ≃+* F') :
    (W.map (σ : F →+* F')).IsElliptic ∧ (W.map (σ : F →+* F')).j = σ W.j ∧
      Function.Bijective (mapPoint (σ : F →+* F') (W₀ := W)) :=
  ⟨inferInstance, map_j W (σ : F →+* F'), mapPoint_bijective W σ⟩

end WeierstrassCurve
