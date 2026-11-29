/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTransport

/-!
# Conjugating an elliptic curve and its points by a field isomorphism

`WeierstrassCurve.map_ringEquiv_properties`: let `σ : F ≃+* F'` be an isomorphism of fields and
`W` an elliptic curve over `F`. The curve `W^σ = W.map σ` obtained by applying `σ` to the
coefficients is elliptic (Mathlib's `WeierstrassCurve.instIsEllipticMap`), its `j`-invariant is
`σ(j(W))` (Mathlib's `WeierstrassCurve.map_j`), and `P ↦ P^σ`, sending `(x, y)` to
`(σ x, σ y)` (`WeierstrassCurve.mapPoint`), is a bijective group homomorphism
`W(F) → W^σ(F')`.

`mapPoint` is injective for any ring homomorphism of fields (`WeierstrassCurve.mapPoint_injective`);
for an isomorphism, a point `(x, y)` of `W^σ` is the image of `(σ⁻¹ x, σ⁻¹ y)`, a point of
`(W^σ)^{σ⁻¹} = W`.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 20, proof of
  Theorem 20.12, p. 6 (cited as stated), for `σ ∈ Gal(Q̄/Q)`.
* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Chapter 12, p. 124
  (cited as stated), for automorphisms of `ℂ`: "Clearly `j(σE) = σ j(E)`."
-/

@[expose] public section

namespace WeierstrassCurve

variable {F F' : Type*} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']

/-- **Conjugating an elliptic curve and its points by a field isomorphism.** Let `σ : F ≃+* F'`
be an isomorphism of fields and `W` an elliptic curve over `F`, and let `W^σ = W.map σ` be the
curve obtained by applying `σ` to the coefficients of `W`. Then `W^σ` is an elliptic curve, its
`j`-invariant is `σ(j(W))`, and the group homomorphism `P ↦ P^σ` from the points of `W` over `F`
to those of `W^σ` over `F'`, sending `(x, y)` to `(σ x, σ y)` and the point at infinity to the
point at infinity (`WeierstrassCurve.mapPoint`), is bijective. -/
theorem map_ringEquiv_properties (W : WeierstrassCurve F) [W.IsElliptic] (σ : F ≃+* F') :
    (W.map (σ : F →+* F')).IsElliptic ∧ (W.map (σ : F →+* F')).j = σ W.j ∧
      Function.Bijective (mapPoint (σ : F →+* F') (W₀ := W)) := by
  refine ⟨inferInstance, map_j W (σ : F →+* F'), mapPoint_injective _, ?_⟩
  have hW : (W.map (σ : F →+* F')).map (σ.symm : F' →+* F) = W := by
    rw [map_map]
    convert map_id W
    ext x
    simp
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, map_zero _⟩
  · have h' : W.toAffine.Nonsingular (σ.symm x) (σ.symm y) := by
      have := ((W.map (σ : F →+* F')).toAffine.map_nonsingular (σ.symm : F' →+* F).injective
        x y).mpr h
      have e : (W.map (σ : F →+* F')).toAffine.map (σ.symm : F' →+* F) = W.toAffine :=
        congrArg WeierstrassCurve.toAffine hW
      rw [e] at this
      exact this
    refine ⟨.some _ _ h', ?_⟩
    rw [mapPoint_some]
    simp

end WeierstrassCurve
