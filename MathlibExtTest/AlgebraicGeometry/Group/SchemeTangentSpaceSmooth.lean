/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceSmooth

/-! Tests for `MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceSmooth`. -/

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry

namespace SchemeTangentSpaceSmoothTest

#check @Scheme.finrank_tangentSpace_of_smoothOfRelativeDimension
#check @Scheme.surjective_algebraMap_residueField_pointOfSection

/-- The Lie algebra of a group scheme smooth of relative dimension `d` has dimension `d`. -/
example {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G] (d : ℕ)
    [SmoothOfRelativeDimension d G.hom] :
    Module.finrank k (GrpObj.lie G) = d :=
  Scheme.finrank_tangentSpace_of_smoothOfRelativeDimension d η[G]

end SchemeTangentSpaceSmoothTest
