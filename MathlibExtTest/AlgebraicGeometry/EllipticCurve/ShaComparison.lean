/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.ShaComparison

/-!
# The Tate-Shafarevich group of a Weierstrass curve with local algebraic closures

The points over the algebraic closure of an extension are a discrete module on which its absolute
Galois group acts through automorphisms over the base field; the comparison of points is
equivariant and injective; Mathlib's Tate-Shafarevich group lies in the one with local coefficients
over the algebraic closures of the extensions, with equality under the injectivity of the local
maps; for the empty family both groups are everything.
-/

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u v

namespace MathlibExtTest.ShaComparison

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
  (L : Type u) [Field L] [Algebra K L] [DecidableEq (AlgebraicClosure L)]

example : DiscreteTopology (W.galoisPointsOver L) := inferInstance

example (σ τ : Field.absoluteGaloisGroup L) (P : (W.toAffine⁄(AlgebraicClosure L)).Point) :
    (W.galoisPointsOver L).ρ (σ * τ) P =
      (W.galoisPointsOver L).ρ σ ((W.galoisPointsOver L).ρ τ P) :=
  (W.galoisPointsOver L).ρ.apply_apply σ τ P |>.symm

example (σ : Field.absoluteGaloisGroup L) (P : (W.toAffine⁄(AlgebraicClosure K)).Point) :
    (W.galoisPointsLocalMap L).hom
        (W.galoisPoints.ρ (Field.absoluteGaloisGroup.map (algebraMap K L) σ) P) =
      (W.galoisPointsOver L).ρ σ ((W.galoisPointsLocalMap L).hom P) :=
  TopRep.hom_comm_apply (W.galoisPointsLocalMap L) σ P

example : (W.galoisPointsLocalMap L).hom 0 = 0 := by
  simp

example (P Q : (W.toAffine⁄(AlgebraicClosure K)).Point)
    (h : (W.galoisPointsLocalMap L).hom P = (W.galoisPointsLocalMap L).hom Q) : P = Q :=
  WeierstrassCurve.Affine.Point.map_injective
    (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) h

variable {V : Type v} (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
  [∀ v, DecidableEq (AlgebraicClosure (f v))]

example (x : continuousCohomology 1 W.galoisPoints)
    (hx : x ∈ ContinuousCohomology.tateShafarevich f W.galoisPoints 1) :
    x ∈ W.tateShafarevich f :=
  W.tateShafarevich_galoisPoints_le f hx

example (h : ∀ v, Function.Injective (ContinuousCohomology.map
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup (f v)))
      (X := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
        Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) W.galoisPoints)
      (Y := W.galoisPointsOver (f v)) (W.galoisPointsLocalMap (f v)) 1).hom) :
    W.tateShafarevich f = ContinuousCohomology.tateShafarevich f W.galoisPoints 1 :=
  W.tateShafarevich_eq_of_injective f h

example (g : Empty → Type u) [∀ v, Field (g v)] [∀ v, Algebra K (g v)]
    [∀ v, DecidableEq (AlgebraicClosure (g v))] : W.tateShafarevich g = ⊤ := by
  ext x
  simp

end MathlibExtTest.ShaComparison
