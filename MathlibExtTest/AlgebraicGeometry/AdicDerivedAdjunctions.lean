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

-- On every bounded-below complex, the unit of the derived open adjunction is the expected unit.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j]
    [(pushforward E j).IsRightAdjoint] [(pullback E j).IsRightAdjoint] [ModuleInjectives E]
    [PreservesFiniteLimits (extensionByZero E j)] [PreservesFiniteLimits (pullback E j)]
    (K : Cochains E X) :
    (openDerivedAdjunction E j).adjunction.unit.app (DerivedCategory.Plus.Q.obj K) =
      normalizedExtensionUnit E j K :=
  (openDerivedAdjunction E j).unit_normalization K

-- Derived extension by zero is left adjoint to derived restriction.
noncomputable example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j]
    [(pushforward E j).IsRightAdjoint] [(pullback E j).IsRightAdjoint] [ModuleInjectives E]
    [PreservesFiniteLimits (extensionByZero E j)] [PreservesFiniteLimits (pullback E j)]
    (K : Derived E X) (L : Derived E Y) :
    ((derivedExtensionByZero E j).obj K ⟶ L) ≃ (K ⟶ (derivedPullback E j).obj L) :=
  (openDerivedAdjunction E j).adjunction.homEquiv K L

-- For sheaves of `R`-modules, the unit of `Lf^* ⊣ Rf_*` on every complex is the expected unit.
open WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted in
example (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X)
    (K : AdicDerivedContracts.Cochains R X) :
    (derivedAdjunction R f).adjunction.unit.app (DerivedCategory.Plus.Q.obj K) =
      AdicDerivedContracts.normalizedDerivedUnit R f K :=
  (derivedAdjunction R f).unit_normalization K
