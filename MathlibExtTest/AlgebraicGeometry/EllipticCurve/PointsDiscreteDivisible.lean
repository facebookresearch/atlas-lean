/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.PointsDiscreteDivisible
import MathlibExt.AlgebraicGeometry.EllipticCurve.ShaComparison
import MathlibExt.RepresentationTheory.Homological.ContCohomology.KummerMap
import MathlibExt.RepresentationTheory.Homological.ContCohomology.SelmerGroup

/-!
# The points of an elliptic curve as a discrete divisible Galois module

The generic Kummer sequence, Kummer map and Selmer sequence applied to the points of an elliptic
curve over an algebraic closure, the comparison of the generic `m`-torsion with the `m`-torsion
points, and the Tate-Shafarevich group with local coefficients over the algebraic closures of the
extensions as a group along comparison maps.
-/

open CategoryTheory
open scoped Pointwise

universe u v

namespace MathlibExtTest.PointsDiscreteDivisible

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
  [W.IsElliptic] {m : ℕ}

example (hm : m ≠ 0) : TopRep.ContShortExact (W.galoisPoints.kummerShortComplex m) :=
  W.galoisPoints.kummerShortComplex_contShortExact (𝓜 := {m | m ≠ 0}) hm

example [LocallyCompactSpace (Field.absoluteGaloisGroup K)] (hm : m ≠ 0) :
    (W.galoisPoints.kummerMap (𝓜 := {m | m ≠ 0}) hm).ker =
      m • (⊤ : AddSubgroup ((TopRep.invariantsFunctor ℤ _).obj W.galoisPoints)) :=
  W.galoisPoints.ker_kummerMap hm

example (m : ℕ) (y : W.galoisPoints.torsionBy m) :
    (W.toAffine.torsionTopRepι (AlgebraicClosure K) m).hom
        ((W.galoisPointsTorsionByIso m).hom.hom y) = (W.galoisPoints.torsionByι m).hom y := by
  rw [← W.galoisPointsTorsionByIso_hom_comp m]
  rfl

example (m : ℕ) (y : W.galoisTorsion m) :
    (W.galoisPointsTorsionByIso m).hom ((W.galoisPointsTorsionByIso m).inv y) = y :=
  Iso.inv_hom_id_apply _ _

example [LocallyCompactSpace (Field.absoluteGaloisGroup K)] {V : Type v} (f : V → Type u)
    [∀ i, Field (f i)] [∀ i, Algebra K (f i)] [∀ i, DecidableEq (AlgebraicClosure (f i))]
    (hm : m ≠ 0) (x : W.tateShafarevich f) (hx : (m : ℤ) • x = 0) :
    ∃ c, W.galoisPoints.selmerToSha (fun i => Field.absoluteGaloisGroup.map (algebraMap K (f i)))
      (fun i => W.galoisPointsLocalMap (f i)) m c =
        ⟨x.1, (W.tateShafarevich_eq_tateShafarevichAlong f) ▸ x.2⟩ := by
  refine AddMonoidHom.mem_range.1 ?_
  rw [W.galoisPoints.range_selmerToSha _ _ (𝓜 := {m | m ≠ 0}) hm]
  exact Subtype.ext (congrArg Subtype.val hx)

end MathlibExtTest.PointsDiscreteDivisible
