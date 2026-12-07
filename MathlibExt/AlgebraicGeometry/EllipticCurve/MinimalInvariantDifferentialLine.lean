/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.AffineInvariantDifferential
public import MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalWeierstrassUnique

/-!
# The integral structure on invariant differentials at a finite place

Let `R` be a discrete valuation ring with fraction field `K` and let `W` be an elliptic Weierstrass
curve over `K`. If `W` and `C • W` are both minimal Weierstrass equations over `R`
(`WeierstrassCurve.IsMinimal`), their invariant differentials span the same `R`-line:
`R ω_{C • W} = R ω_W` (`WeierstrassCurve.span_invariantDifferential_variableChange_of_isMinimal`).

As for `WeierstrassCurve.invariantDifferential`, the differentials of a Weierstrass equation `W` are
the Kähler differentials `Ω¹_{A_W/K}` of its affine coordinate ring `A_W = W.MvCoordinateRing`.
The two equations have different coordinate rings, which the variable change identifies by
`WeierstrassCurve.variableChangeEquiv`, and the comparison of the lines is made through the induced
map `WeierstrassCurve.kaehlerMapAlgHom` on differentials.
-/

@[expose] public section

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- **The integral structure on invariant differentials at a finite place.** Let `R` be a discrete
valuation ring with fraction field `K`, let `W` be an elliptic Weierstrass curve over `K` and `C` a
variable change such that `W` and `W' = C • W` are both minimal Weierstrass equations over `R`.
Then the `R`-line spanned by the invariant differential `ω_{W'}` is the image of the `R`-line
spanned by `ω_W`: `R ω_{W'} = R ω_W`. So the `R`-line `R ω_W`, for a minimal equation `W`, does not
depend on the minimal equation chosen.

The differentials of `W` are the Kähler differentials `Ω¹_{A_W/K}` of its affine coordinate ring
`A_W` (`WeierstrassCurve.MvCoordinateRing`), as for `WeierstrassCurve.invariantDifferential`, and
`R ω_W = R ω_{W'}` is read through the isomorphism `Ω¹_{A_W/K} ≅ Ω¹_{A_{W'}/K}` induced by the
variable change (`WeierstrassCurve.kaehlerMapAlgHom` of `WeierstrassCurve.variableChangeEquiv`).

Source: B. Conrad, "Minimal models for elliptic curves", notes, version of 21 November 2015, p. 6
(the preferred invariant differential of a planar equation, and Corollary 2.10 on the `R`-lines of
invariant differentials of Weierstrass models). -/
theorem span_invariantDifferential_variableChange_of_isMinimal (W : WeierstrassCurve K)
    [W.IsElliptic] (C : VariableChange K) [IsMinimal R W] [IsMinimal R (C • W)] :
    Submodule.span R {(C • W).invariantDifferential (C • W).isUnit_Δ.ne_zero} =
      (Submodule.span R {W.invariantDifferential W.isUnit_Δ.ne_zero}).map
        ((kaehlerMapAlgHom (W.variableChangeEquiv C).toAlgHom).restrictScalars R) := by
  obtain ⟨u, hu⟩ := exists_unit_eq_u_of_isMinimal R W C
  have hω := (invariantDifferential_variableChange W C W.isUnit_Δ.ne_zero).2
  have hinv : ((C.u⁻¹ : Kˣ) : K) = algebraMap R K ((u⁻¹ : Rˣ) : R) := by
    rw [map_units_inv, hu, Units.val_inv_eq_inv_val]
  rw [Submodule.map_span, Set.image_singleton, LinearMap.restrictScalars_apply, hω, hinv,
    algebraMap_smul]
  exact (Submodule.span_singleton_smul_eq (u⁻¹).isUnit _).symm

end WeierstrassCurve
