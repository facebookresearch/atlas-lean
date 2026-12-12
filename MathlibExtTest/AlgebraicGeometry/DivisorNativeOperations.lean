/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DivisorSectionCoherence

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open DeligneFaltingsCategories DivisorNativeOperations ModuleTensorPullbackSections
open LineBundleTaskContracts GeometricHiggsFamilies CoherentCurveLinearSeries
open WantedExt.AlgebraicGeometry.DivisorNativeOperations

-- The symmetry exchanges the chosen sections, not merely the underlying invertible sheaves.
example (X : Scheme.{0}) (L M : DivisorObject X) :
    (tensor nativeDivisors.landing X L M).sectionMap ≫ (tensorSwap X L.module M.module).hom =
      (tensor nativeDivisors.landing X M L).sectionMap := nativeDivisors.coherence.symmetry X L M

-- Pulling back a local pure tensor of two sections, then applying the monoidal comparison,
-- gives the tensor of the pulled-back sections, including after restriction to a smaller open.
example {X Y : Scheme.{0}} (f : X ⟶ Y) (L M : DivisorObject Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(L.module, U)) (t : Γ(M.module, U)) :
    ((((nativeDivisors.realization.pullbackTensorData f).comparison L.module M.module).hom.val.app (op V)).hom
      (localPullbackOn f _ U V h (localTensor L.module M.module U s t)) =
        localTensor _ _ V (localPullbackOn f L.module U V h s) (localPullbackOn f M.module U V h t) :=
  (nativeDivisors.realization.pullbackTensorData f).local_normalization _ _ U V h s t

-- In a tower, transport of the twice-pulled section uses the module pullback composition isomorphism.
example {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (L : DivisorObject X) :
    (pullback nativeDivisors.landing f (pullback nativeDivisors.landing g L)).sectionMap ≫
      (Scheme.Modules.pullbackComp f g).hom.app L.module =
        (pullback nativeDivisors.landing (f ≫ g) L).sectionMap := by
  rw [← nativeDivisors.realization.composition_module f g L]
  exact ((nativeDivisors.realization.pullbackComposition f g).hom.app L).section_eq
