/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicDerivedAdjunctions

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicRingedSiteOperations AdicDerivedCompactSupports
open WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

attribute [local instance] HasDerivedCategory.standard

-- On every bounded-below complex, the unit of the derived adjunction is the expected unit.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (f : X ⟶ Y) [(pushforward E f).IsRightAdjoint]
    [PreservesFiniteLimits (pullback E f)] [ModuleInjectives E] (K : Cochains E Y) :
    (imageDerivedAdjunction E f).adjunction.unit.app (DerivedCategory.Plus.Q.obj K) =
      normalizedImageUnit E f K :=
  (imageDerivedAdjunction E f).unit_normalization K

-- The derived adjunction gives the hom-set bijection between derived inverse and direct image.
noncomputable example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (f : X ⟶ Y) [(pushforward E f).IsRightAdjoint]
    [PreservesFiniteLimits (pullback E f)] [ModuleInjectives E] (K : Derived E Y)
    (L : Derived E X) :
    ((derivedPullback E f).obj K ⟶ L) ≃ (K ⟶ (derivedPushforward E f).obj L) :=
  (imageDerivedAdjunction E f).adjunction.homEquiv K L
