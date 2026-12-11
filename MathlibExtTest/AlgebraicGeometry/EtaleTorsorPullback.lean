/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EtaleTorsorPullback

/-! Tests for `MathlibExt.AlgebraicGeometry.EtaleTorsorPullback`. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

namespace MathlibExtTest.AlgebraicGeometry.EtaleTorsorPullback

#check @torsorPullback
#check @torsorClass_torsorPullback

/-- `α^*[P] = [P ×_X Y]` for an isomorphism `α : Y ≅ X`. -/
example {Y X : Scheme.{0}} [HasExt.{2} (Coefficients X)] [HasExt.{2} (Coefficients Y)]
    (α : Y ≅ X) {M : Coefficients X} (T : SheafTorsor M) :
    (torsorPullback α T).torsorClass =
      cohomologyPullback α.hom ((pullbackIsoPushforwardInv α).hom.app M) 1 T.torsorClass :=
  torsorClass_torsorPullback α T

/-- Isomorphic torsors have pullbacks with the same class. -/
example {Y X : Scheme.{0}} [HasExt.{2} (Coefficients X)] [HasExt.{2} (Coefficients Y)]
    (α : Y ≅ X) {M : Coefficients X} {T T' : SheafTorsor M} (e : T ≅ T') :
    (torsorPullback α T).torsorClass = (torsorPullback α T').torsorClass := by
  rw [torsorClass_torsorPullback, torsorClass_torsorPullback,
    SheafTorsor.torsorClass_eq_of_hom e.hom]

end MathlibExtTest.AlgebraicGeometry.EtaleTorsorPullback
