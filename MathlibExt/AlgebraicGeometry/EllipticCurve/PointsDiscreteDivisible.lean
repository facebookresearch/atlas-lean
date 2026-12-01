/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerSequence
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ShaComparison
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.SelmerGroup

/-! # The points of an elliptic curve as a discrete divisible Galois module

Let `W` be an elliptic curve over a field `K`. The points of `W` over `AlgebraicClosure K`, as the
discrete representation `W.galoisPoints` of `Field.absoluteGaloisGroup K`, are discrete divisible
for the set of all `m ≠ 0` (`TopRep.IsDiscreteDivisible`): every point has an open stabilizer, and
multiplication by every `m ≠ 0` is surjective on the points over an algebraically closed field, in
every characteristic. So the generic Kummer sequence, Kummer map and Selmer sequence of
`TopRep.kummerShortComplex`, `TopRep.kummerMap` and `TopRep.selmerGroup` apply to `W.galoisPoints`.

The generic `m`-torsion `W.galoisPoints.torsionBy m` and the `m`-torsion points `W.galoisTorsion m`
have the same carrier, the `m`-torsion submodule of the points, with the subspace topology of the
discrete topology and the discrete topology: they are isomorphic
(`WeierstrassCurve.galoisPointsTorsionByIso`) by an isomorphism that commutes with the two
inclusions (`WeierstrassCurve.galoisPointsTorsionByIso_hom_comp`). The classical Tate-Shafarevich
group `WeierstrassCurve.tateShafarevich` is the Tate-Shafarevich group along the comparison maps
`WeierstrassCurve.galoisPointsLocalMap`
(`WeierstrassCurve.tateShafarevich_eq_tateShafarevichAlong`).
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u v

namespace WeierstrassCurve

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)

/-- The points of an elliptic curve `W` over `K` with coordinates in `AlgebraicClosure K`, as the
discrete representation `W.galoisPoints` of `Field.absoluteGaloisGroup K`, are discrete divisible
for the set `{m | m ≠ 0}`: every point has an open stabilizer, and multiplication by every `m ≠ 0`
is surjective. -/
instance instIsDiscreteDivisibleGaloisPoints [W.IsElliptic] :
    W.galoisPoints.IsDiscreteDivisible {m | m ≠ 0} where
  isOpen_setOf_ρ_eq y :=
    (TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff ℤ (Field.absoluteGaloisGroup K)
      (W.toAffine⁄(AlgebraicClosure K)).Point y).2
      (Affine.Point.isOpen_stabilizer_absoluteGaloisGroup y)
  nsmul_surjective m hm y := by
    obtain ⟨s, hs⟩ := (W.kummer_contShortExact (m := m) hm).exists_section
    exact ⟨s y, (natCast_zsmul (s y) m).symm.trans (hs y)⟩

/-- The generic `m`-torsion `W.galoisPoints.torsionBy m` of the points of `W` over
`AlgebraicClosure K` is isomorphic to the `m`-torsion points `W.galoisTorsion m`, as objects of
`TopRep ℤ (Field.absoluteGaloisGroup K)`: both have the `m`-torsion submodule of the points as
carrier, with discrete topologies, and the isomorphism is the identity on elements. -/
noncomputable def galoisPointsTorsionByIso (m : ℕ) :
    W.galoisPoints.torsionBy m ≅ W.galoisTorsion m where
  hom := ConcreteCategory.ofHom (C := TopRep.{u} ℤ (Field.absoluteGaloisGroup K))
    ⟨⟨{ toFun := fun y => ⟨y.1, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl },
      continuous_of_discreteTopology⟩, fun _ => DFunLike.ext _ _ fun _ => rfl⟩
  inv := ConcreteCategory.ofHom (C := TopRep.{u} ℤ (Field.absoluteGaloisGroup K))
    ⟨⟨{ toFun := fun y => ⟨y.1, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl },
      continuous_of_discreteTopology⟩, fun _ => DFunLike.ext _ _ fun _ => rfl⟩
  hom_inv_id := TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.ext _ _ fun _ => rfl))
  inv_hom_id := TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.ext _ _ fun _ => rfl))

/-- The isomorphism `W.galoisPointsTorsionByIso m` commutes with the inclusions of the `m`-torsion
into the points: followed by the inclusion `W.toAffine.torsionTopRepι (AlgebraicClosure K) m` of
the `m`-torsion points, it is the inclusion `W.galoisPoints.torsionByι m` of the generic
`m`-torsion. -/
theorem galoisPointsTorsionByIso_hom_comp (m : ℕ) :
    (W.galoisPointsTorsionByIso m).hom ≫ W.toAffine.torsionTopRepι (AlgebraicClosure K) m =
      W.galoisPoints.torsionByι m :=
  TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.ext _ _ fun _ => rfl))

/-- The classical Tate-Shafarevich group `W.tateShafarevich f` of the Weierstrass curve `W` over
`K`, relative to a family `f` of field extensions of `K`, is the Tate-Shafarevich group of
`W.galoisPoints` along the maps `Field.absoluteGaloisGroup.map (algebraMap K (f i))` and the
comparisons of points `W.galoisPointsLocalMap (f i)`. -/
theorem tateShafarevich_eq_tateShafarevichAlong {V : Type v} (f : V → Type u)
    [∀ i, Field (f i)] [∀ i, Algebra K (f i)] [∀ i, DecidableEq (AlgebraicClosure (f i))] :
    W.tateShafarevich f = ContinuousCohomology.tateShafarevichAlong
      (fun i => Field.absoluteGaloisGroup.map (algebraMap K (f i)))
      (fun i => W.galoisPointsLocalMap (f i)) 1 :=
  rfl

end WeierstrassCurve
