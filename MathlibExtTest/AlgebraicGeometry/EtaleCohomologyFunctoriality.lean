/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

/-! Tests for `MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality`. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

namespace EtaleCohomologyFunctorialityTest

#check @pullbackAdjunction
#check @constantSheafPullbackIso
#check @cohomologyPullback
#check @constantCohomologyPullback

-- Inverse image along a morphism of schemes is exact.
example {Y X : Scheme.{0}} (g : Y ⟶ X) : Limits.PreservesFiniteLimits (pullback g) :=
  inferInstance
example {Y X : Scheme.{0}} (g : Y ⟶ X) : Limits.PreservesFiniteColimits (pullback g) :=
  inferInstance

-- Inverse image of a short exact sequence of étale sheaves is short exact.
example {Y X : Scheme.{0}} (g : Y ⟶ X) (S : ShortComplex (Coefficients X)) (hS : S.ShortExact) :
    (S.map (pullback g)).ShortExact :=
  hS.map_of_exact (pullback g)

-- The inverse image of the constant sheaf `ℤ` is the constant sheaf `ℤ`.
noncomputable example {Y X : Scheme.{0}} (g : Y ⟶ X) :
    (pullback g).obj (constantUnit X) ≅ constantUnit Y :=
  constantUnitPullbackIso g

-- Inverse image along an isomorphism `α` is direct image along `α⁻¹`.
noncomputable example {Y X : Scheme.{0}} (α : Y ≅ X) : pullback α.hom ≅ pushforward α.inv :=
  pullbackIsoPushforwardInv α

end EtaleCohomologyFunctorialityTest
