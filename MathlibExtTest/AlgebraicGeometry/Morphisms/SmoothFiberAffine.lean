/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Morphisms.SmoothFiberAffine

/-! Tests for `MathlibExt.AlgebraicGeometry.Morphisms.SmoothFiberAffine`. -/

open AlgebraicGeometry CategoryTheory Limits

namespace SmoothFiberAffineTest

#check @AlgebraicGeometry.Spec.mem_smoothLocus_of_mem_smoothLocus_fiber

/-- The morphism of affine schemes of a ring map of finite presentation is locally of finite
presentation, so its smooth locus and those of its fibres are defined. -/
example (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (y : Spec (CommRingCat.of R)) :
    LocallyOfFinitePresentation
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberToSpecResidueField y) :=
  inferInstance

/-- If every fibre is smooth at the points over it, then every point is in the smooth locus. -/
example (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.FinitePresentation R S]
    (h : ∀ y,
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberToSpecResidueField y).smoothLocus = ⊤) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).smoothLocus = ⊤ :=
  eq_top_iff.mpr fun x _ => Spec.mem_smoothLocus_of_mem_smoothLocus_fiber R S x
    ((h _).symm ▸ trivial)

end SmoothFiberAffineTest
