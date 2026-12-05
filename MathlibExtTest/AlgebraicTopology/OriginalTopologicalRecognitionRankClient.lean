/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHModelStructure

open CategoryTheory HomotopicalAlgebra

universe u v

noncomputable section

section CompactlyGeneratedReadback

open CompactlyGenerated

example :
    CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenI =
      SmallObject.functorialFactorizationData
        CompactlyGenerated.realizedBoundaryInclusions.{u, v} realizedGeneratorCardinal.{v} := rfl

example :
    CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenK =
      SmallObject.functorialFactorizationData
        CompactlyGenerated.realizedHornInclusions.{u, v} realizedGeneratorCardinal.{v} := rfl

example (a : Arrow CompactlyGenerated.{u, v}) :
    (CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenI.i.app a) ≫
      (CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenI.p.app a) = a.hom :=
  CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenI.fac_app (f := a)

example (a : Arrow CompactlyGenerated.{u, v}) :
    (CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenK.i.app a) ≫
      (CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenK.p.app a) = a.hom :=
  CompactlyGenerated.recognitionAtOriginalRank.{u, v}.givenK.fac_app (f := a)

end CompactlyGeneratedReadback

section CGWHReadback

open CGWH

example :
    CGWH.recognitionAtOriginalRank.{u, v}.givenI =
      SmallObject.functorialFactorizationData
        CGWH.realizedBoundaryInclusions.{u, v} realizedGeneratorCardinal.{v} := rfl

example :
    CGWH.recognitionAtOriginalRank.{u, v}.givenK =
      SmallObject.functorialFactorizationData
        CGWH.realizedHornInclusions.{u, v} realizedGeneratorCardinal.{v} := rfl

example (a : Arrow CGWH.{u, v}) :
    (CGWH.recognitionAtOriginalRank.{u, v}.givenI.i.app a) ≫
      (CGWH.recognitionAtOriginalRank.{u, v}.givenI.p.app a) = a.hom :=
  CGWH.recognitionAtOriginalRank.{u, v}.givenI.fac_app (f := a)

example (a : Arrow CGWH.{u, v}) :
    (CGWH.recognitionAtOriginalRank.{u, v}.givenK.i.app a) ≫
      (CGWH.recognitionAtOriginalRank.{u, v}.givenK.p.app a) = a.hom :=
  CGWH.recognitionAtOriginalRank.{u, v}.givenK.fac_app (f := a)

end CGWHReadback
