/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTopRep
public import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupMap

/-! # The classical Tate-Shafarevich group of an elliptic curve

Let `W` be a Weierstrass curve over a field `K` and let `f : V → Type u` be a family of field
extensions of `K`. Mathlib's `ContinuousCohomology.tateShafarevich f W.galoisPoints 1` consists of
the classes in `H¹(G_K, W(AlgebraicClosure K))` that vanish in
`H¹(G_{f v}, W(AlgebraicClosure K))` for every `v`, the coefficients staying the points over
`AlgebraicClosure K`, on which `G_{f v} = Field.absoluteGaloisGroup (f v)` acts through
`Field.absoluteGaloisGroup.map (algebraMap K (f v))`. The classical group asks instead for the
classes to vanish in `H¹(G_{f v}, W(AlgebraicClosure (f v)))`.

For a field extension `L` of `K`, this file defines

* `WeierstrassCurve.galoisPointsOver W L`: the points of `W` over `AlgebraicClosure L` as a discrete
  `Field.absoluteGaloisGroup L`-module, `G_L` acting through `Gal(AlgebraicClosure L/K)`;
* `WeierstrassCurve.galoisPointsLocalMap W L`: the `G_L`-equivariant map from the points over
  `AlgebraicClosure K` to the points over `AlgebraicClosure L` induced by the embedding
  `Field.absoluteGaloisGroup.algebraicClosureAlgHom K L` behind `Field.absoluteGaloisGroup.map`;
  it is injective (`WeierstrassCurve.galoisPointsLocalMap_injective`), and the map it induces on
  continuous cohomology factors through Mathlib's restriction
  (`WeierstrassCurve.map_galoisPointsLocalMap`);
* `WeierstrassCurve.tateShafarevich W f`: the classical Tate-Shafarevich group, the classes in
  `H¹(G_K, W(AlgebraicClosure K))` whose image under the maps induced by
  `WeierstrassCurve.galoisPointsLocalMap W (f v)` vanishes for every `v`.

Mathlib's group is contained in the classical one
(`WeierstrassCurve.tateShafarevich_galoisPoints_le`), and the two are equal when every local map
`H¹(G_{f v}, W(AlgebraicClosure K)) → H¹(G_{f v}, W(AlgebraicClosure (f v)))` is injective
(`WeierstrassCurve.tateShafarevich_eq_of_injective`). For an abelian variety over the field of
fractions of an excellent henselian discrete valuation ring with finite residue field, the map from
its `H¹` to that of the completion is an isomorphism (Milne, Remark I.3.10 (a)): this is the
injectivity hypothesis at a finite place of a number field.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006,
  <https://www.jmilne.org/math/Books/ADTnot.pdf>: Chapter I, Remark 3.10 (a), pp. 47–48.
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u v

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K)
  (L : Type u) [Field L] [Algebra K L] [DecidableEq (AlgebraicClosure L)]

/-- The points of the Weierstrass curve `W` over `K` with coordinates in `AlgebraicClosure L`, for a
field extension `L` of `K`, as an object of `TopRep ℤ (Field.absoluteGaloisGroup L)`: the object
`W.toAffine.pointsTopRep (AlgebraicClosure L)` of `TopRep ℤ Gal(AlgebraicClosure L/K)`, with the
discrete topology, restricted along `AlgEquiv.restrictScalarsHom K`, so that
`σ : Field.absoluteGaloisGroup L` acts by applying `σ` to the coordinates. -/
noncomputable abbrev galoisPointsOver : TopRep.{u} ℤ (Field.absoluteGaloisGroup L) :=
  TopRep.res (H := Field.absoluteGaloisGroup L) (AlgEquiv.restrictScalarsHom K)
    (W.toAffine.pointsTopRep (AlgebraicClosure L))

-- An element of `Field.absoluteGaloisGroup L` acts on a point over `AlgebraicClosure L` as an
-- automorphism over `K`.
@[simp]
theorem galoisPointsOver_ρ_apply (σ : Field.absoluteGaloisGroup L)
    (P : (W.toAffine⁄(AlgebraicClosure L)).Point) :
    (W.galoisPointsOver L).ρ σ P =
      AlgEquiv.restrictScalars K (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) • P :=
  rfl

variable [DecidableEq (AlgebraicClosure K)]

/-- The comparison of the points of the Weierstrass curve `W` over `AlgebraicClosure K` with its
points over `AlgebraicClosure L`, for a field extension `L` of `K`: the map
`P ↦ Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) P`, as a morphism in
`TopRep ℤ (Field.absoluteGaloisGroup L)` from the restriction of `W.galoisPoints` along
`Field.absoluteGaloisGroup.map (algebraMap K L)` to `W.galoisPointsOver L`. -/
noncomputable def galoisPointsLocalMap :
    TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) W.galoisPoints ⟶
      W.galoisPointsOver L :=
  TopRep.ofHom
    ⟨⟨(Affine.Point.map (W' := W.toAffine)
        (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L)).toIntLinearMap,
      continuous_of_discreteTopology⟩, fun σ => by
      refine ContinuousLinearMap.ext fun P => ?_
      change Affine.Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L)
          (Affine.Point.map (AlgEquiv.toAlgHom
            (Field.absoluteGaloisGroup.map (algebraMap K L) σ)) P) =
        Affine.Point.map (AlgEquiv.toAlgHom (AlgEquiv.restrictScalars K
            (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)))
          (Affine.Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) P)
      have h : (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L).comp
          (AlgEquiv.toAlgHom (Field.absoluteGaloisGroup.map (algebraMap K L) σ)) =
          (AlgEquiv.toAlgHom (AlgEquiv.restrictScalars K
            (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))).comp
            (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) :=
        AlgHom.ext fun x =>
          Field.absoluteGaloisGroup.algebraicClosureMap_map_smul (algebraMap K L) σ x
      rw [Affine.Point.map_map, Affine.Point.map_map, h]⟩

-- The comparison applies `Field.absoluteGaloisGroup.algebraicClosureAlgHom K L` to the coordinates.
@[simp]
theorem galoisPointsLocalMap_apply (P : (W.toAffine⁄(AlgebraicClosure K)).Point) :
    (W.galoisPointsLocalMap L).hom P =
      Affine.Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) P :=
  rfl

-- The comparison of points is injective.
theorem galoisPointsLocalMap_injective : Function.Injective (W.galoisPointsLocalMap L).hom :=
  fun _ _ h => Affine.Point.map_injective (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) h

-- The map induced on continuous cohomology is Mathlib's restriction along
-- `Field.absoluteGaloisGroup.map (algebraMap K L)` followed by the change of coefficients.
theorem map_galoisPointsLocalMap (n : ℕ) :
    ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
        (W.galoisPointsLocalMap L) n =
      ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 _) n ≫
        ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup L))
          (X := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
            Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) W.galoisPoints)
          (Y := W.galoisPointsOver L) (W.galoisPointsLocalMap L) n :=
  (ContinuousCohomology.map_comp (X := W.galoisPoints)
    (Y := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) W.galoisPoints)
    (Z := W.galoisPointsOver L) (Field.absoluteGaloisGroup.map (algebraMap K L))
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup L)) (𝟙 _) (W.galoisPointsLocalMap L) n)

variable {V : Type v} (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
  [∀ v, DecidableEq (AlgebraicClosure (f v))]

/-- The Tate-Shafarevich group of the Weierstrass curve `W` over `K` relative to a family
`f : V → Type u` of field extensions of `K`, with the classical local groups: the classes in
`H¹(G_K, W(AlgebraicClosure K))`, for `G_K = Field.absoluteGaloisGroup K`, whose image in
`H¹(G_{f v}, W(AlgebraicClosure (f v)))` vanishes for every `v`, the map being induced by
`Field.absoluteGaloisGroup.map (algebraMap K (f v))` and by the comparison of points
`W.galoisPointsLocalMap (f v)`. -/
noncomputable def tateShafarevich : AddSubgroup (continuousCohomology 1 W.galoisPoints) :=
  ⨅ v, (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K (f v)))
    (W.galoisPointsLocalMap (f v)) 1).hom.toAddMonoidHom.ker

-- Membership in the classical Tate-Shafarevich group, by definition.
@[simp]
theorem mem_tateShafarevich (x : continuousCohomology 1 W.galoisPoints) :
    x ∈ W.tateShafarevich f ↔
      ∀ v, (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K (f v)))
        (W.galoisPointsLocalMap (f v)) 1).hom x = 0 :=
  AddSubgroup.mem_iInf

/-- Mathlib's Tate-Shafarevich group `ContinuousCohomology.tateShafarevich f W.galoisPoints 1` of
the Weierstrass curve `W` over `K`, whose local groups keep the coefficients
`W(AlgebraicClosure K)`, is contained in the classical Tate-Shafarevich group
`W.tateShafarevich f`, whose local groups have coefficients `W(AlgebraicClosure (f v))`. -/
theorem tateShafarevich_galoisPoints_le :
    ContinuousCohomology.tateShafarevich f W.galoisPoints 1 ≤ W.tateShafarevich f := by
  intro x hx
  rw [ContinuousCohomology.mem_tateShafarevich] at hx
  rw [mem_tateShafarevich]
  intro v
  rw [map_galoisPointsLocalMap]
  change (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup (f v)))
      (X := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
        Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) W.galoisPoints)
      (Y := W.galoisPointsOver (f v)) (W.galoisPointsLocalMap (f v)) 1).hom
    ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K (f v)))
      (𝟙 _) 1).hom x) = 0
  rw [hx v, map_zero]

/-- Let `W` be a Weierstrass curve over `K` and `f` a family of field extensions of `K`. If for
every `v` the map `H¹(G_{f v}, W(AlgebraicClosure K)) → H¹(G_{f v}, W(AlgebraicClosure (f v)))`
induced by the comparison of points `W.galoisPointsLocalMap (f v)` is injective, then the classical
Tate-Shafarevich group `W.tateShafarevich f` equals Mathlib's
`ContinuousCohomology.tateShafarevich f W.galoisPoints 1`.

At a finite place `v` of a number field `K`, with `f v` the completion, the injectivity comes from
Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Remark 3.10 (a), pp. 47–48: for an
abelian variety `A` over the field of fractions of an excellent henselian discrete valuation ring
with finite residue field, the map from `H¹` of that field with coefficients in `A` to `H¹` of its
completion is an isomorphism. -/
theorem tateShafarevich_eq_of_injective
    (h : ∀ v, Function.Injective (ContinuousCohomology.map
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup (f v)))
      (X := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
        Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) W.galoisPoints)
      (Y := W.galoisPointsOver (f v)) (W.galoisPointsLocalMap (f v)) 1).hom) :
    W.tateShafarevich f = ContinuousCohomology.tateShafarevich f W.galoisPoints 1 := by
  refine le_antisymm (fun x hx => ?_) (W.tateShafarevich_galoisPoints_le f)
  rw [mem_tateShafarevich] at hx
  rw [ContinuousCohomology.mem_tateShafarevich]
  intro v
  have hv := hx v
  rw [map_galoisPointsLocalMap] at hv
  apply h v
  rw [map_zero]
  exact hv

end WeierstrassCurve
