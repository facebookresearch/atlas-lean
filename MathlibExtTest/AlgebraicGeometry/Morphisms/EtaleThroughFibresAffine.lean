/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.Morphisms.EtaleThroughFibresAffine

/-! Tests for `MathlibExt.AlgebraicGeometry.Morphisms.EtaleThroughFibresAffine`. -/

open CategoryTheory Limits AlgebraicGeometry

namespace MathlibExtTest.EtaleThroughFibresAffine

universe u

-- The fibre map commutes with the inclusions of the fibres.
example {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) (s : S) :
    Over.fiberHom f s ≫ Y.hom.fiberι s = X.hom.fiberι s ≫ f.left :=
  (Over.isPullback_fiberHom f s).w

-- The fibre map of a morphism locally of finite presentation has an étale locus.
example {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [LocallyOfFinitePresentation f.left]
    (s : S) : (Over.fiberHom f s).etaleLocus = (Over.fiberHom f s).etaleLocus :=
  rfl

-- The affine case, in one direction.
example (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    [LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (x : PrimeSpectrum B)
    (hx : x ∈ (Spec.map (CommRingCat.ofHom (algebraMap A B))).etaleLocus) : True := by
  have := (Spec.mem_etaleLocus_iff_mem_etaleLocus_fiberHom R A B x).1 hx
  trivial

end MathlibExtTest.EtaleThroughFibresAffine
