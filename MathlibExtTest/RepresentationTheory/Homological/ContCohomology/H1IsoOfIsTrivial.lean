/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1IsoOfIsTrivial

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.H1IsoOfIsTrivial`. -/

open ContinuousCohomology

namespace H1IsoOfIsTrivialTest

#check @ContinuousCohomology.H1IsoOfIsTrivial
#check @ContinuousCohomology.H1IsoOfIsTrivial_π_apply_apply
#check @ContinuousCohomology.oneCocyclesIsoOfIsTrivial
#check @ContinuousCohomology.oneCoboundaries_eq_bot_of_isTrivial

variable {k G : Type} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G) [X.ρ.toRepresentation.IsTrivial]

/-- With trivial action, a continuous cohomology class in degree one is determined by the
continuous homomorphism it gives. -/
example (a b : continuousCohomology 1 X)
    (h : ∀ g : G,
      H1IsoOfIsTrivial X a (Additive.ofMul g) = H1IsoOfIsTrivial X b (Additive.ofMul g)) :
    a = b :=
  (H1IsoOfIsTrivial X).injective (ContinuousAddMonoidHom.ext fun g => h (Additive.toMul g))

/-- Every continuous homomorphism `G → X` is the image of a class. -/
example (φ : Additive G →ₜ+ X) : ∃ a : continuousCohomology 1 X, H1IsoOfIsTrivial X a = φ :=
  (H1IsoOfIsTrivial X).surjective φ

end H1IsoOfIsTrivialTest
