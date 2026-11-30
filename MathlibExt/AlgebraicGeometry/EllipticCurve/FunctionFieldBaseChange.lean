/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.Isogeny

/-!
# Base change of the function field of a Weierstrass curve

For a Weierstrass curve `W` over `F` and a ring homomorphism `f : F → L` of fields, the field map
`F(W) → L(W_L)` applying `f` to coefficients (`WeierstrassCurve.mapFunctionField`) preserves the
valuation at infinity (`WeierstrassCurve.valuationAtInfinity_mapFunctionField`). For `f` an
automorphism this is main's `WeierstrassCurve.Isogeny.conjFunctionField`, and the proofs follow
main's.
-/

@[expose] public section

namespace WeierstrassCurve

open Polynomial

variable {F L : Type*} [Field F] [Field L]

/-- The ring map `A_W → A_{W_L}` applying `f` to coefficients, on `p(x) + q(x) y`. -/
private theorem coordinateRingMap_smul_basis' (W : WeierstrassCurve F) (f : F →+* L)
    (p q : F[X]) :
    Affine.CoordinateRing.map W.toAffine f
        (p • (1 : W.toAffine.CoordinateRing) + q • Affine.CoordinateRing.mk W.toAffine X) =
      p.map f • (1 : (W.map f).toAffine.CoordinateRing) +
        q.map f • Affine.CoordinateRing.mk (W.map f).toAffine X := by
  rw [map_add, Affine.CoordinateRing.map_smul, Affine.CoordinateRing.map_smul, map_one,
    Affine.CoordinateRing.map_mk, Polynomial.map_X]

/-- **Base change of function fields.** For a Weierstrass curve `W` over `F` and a ring
homomorphism `f : F → L` of fields, the field map `F(W) → L(W_L)` (`W_L = W.map f`) applying `f` to
coefficients: `x ↦ x`, `y ↦ y`, `c ↦ f c`. -/
noncomputable def mapFunctionField (W : WeierstrassCurve F) (f : F →+* L) :
    W.toAffine.FunctionField →+* (W.map f).toAffine.FunctionField :=
  have hinj : Function.Injective ((algebraMap (W.map f).toAffine.CoordinateRing
      (W.map f).toAffine.FunctionField).comp (Affine.CoordinateRing.map W.toAffine f)) := by
    rw [RingHom.coe_comp]
    exact (IsFractionRing.injective (W.map f).toAffine.CoordinateRing
      (W.map f).toAffine.FunctionField).comp (Affine.CoordinateRing.map_injective f.injective)
  IsFractionRing.lift (A := W.toAffine.CoordinateRing) (K := W.toAffine.FunctionField) hinj

/-- On the coordinate ring, `mapFunctionField` is `Affine.CoordinateRing.map`. -/
theorem mapFunctionField_algebraMap (W : WeierstrassCurve F) (f : F →+* L)
    (a : W.toAffine.CoordinateRing) :
    W.mapFunctionField f (algebraMap _ _ a) =
      algebraMap _ _ (Affine.CoordinateRing.map W.toAffine f a) := by
  unfold mapFunctionField
  exact IsFractionRing.lift_algebraMap _ a

/-- A constant `c` goes to `f c`. -/
theorem mapFunctionField_algebraMap_const (W : WeierstrassCurve F) (f : F →+* L) (c : F) :
    W.mapFunctionField f (algebraMap F _ c) = algebraMap L _ (f c) := by
  rw [IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing W.toAffine.FunctionField c,
    mapFunctionField_algebraMap,
    IsScalarTower.algebraMap_apply L (W.map f).toAffine.CoordinateRing
      (W.map f).toAffine.FunctionField (f c),
    ← W.of_C_eq_algebraMap, ← (W.map f).of_C_eq_algebraMap]
  congr 1
  exact (Affine.CoordinateRing.map_mk (W' := W.toAffine) f (C (C c))).trans (by simp)

/-- `mapFunctionField` preserves the valuation at infinity: it does on `p(x) + q(x) y` by
`WeierstrassCurve.Isogeny.valuationAtInfinity_smul_basis`, as `f` preserves degrees. -/
theorem valuationAtInfinity_mapFunctionField (W : WeierstrassCurve F) (f : F →+* L)
    (g : W.toAffine.FunctionField) :
    (W.map f).valuationAtInfinity (W.mapFunctionField f g) = W.valuationAtInfinity g := by
  have hcr : ∀ a : W.toAffine.CoordinateRing,
      (W.map f).valuationAtInfinity (W.mapFunctionField f (algebraMap _ _ a)) =
        W.valuationAtInfinity (algebraMap _ _ a) := fun a ↦ by
    obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq a
    rw [mapFunctionField_algebraMap, coordinateRingMap_smul_basis',
      Isogeny.valuationAtInfinity_smul_basis, Isogeny.valuationAtInfinity_smul_basis]
    simp only [natDegree_map_eq_of_injective f.injective]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) g
  rw [map_div₀, Valuation.map_div, Valuation.map_div, hcr, hcr]

end WeierstrassCurve
