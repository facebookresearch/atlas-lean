/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives

/-! # Tests for injective presentations of continuous coefficient modules -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ZeroObject
open MathlibExt.AlgebraicGeometry.ContinuousAdicRingModules
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] (X : Scheme)

-- Independently of enough injectives, the zero module sheaf embeds into itself.
example : Nonempty (InjectivePresentation (0 : SheafOfModules.{1} (coefficientRing E X))) :=
  ⟨{ J := 0
     injective := (isZero_zero _).injective
     f := 𝟙 _ }⟩

-- A client obtains an injective presentation for an arbitrary module sheaf.
example (M : SheafOfModules.{1} (coefficientRing E X)) : Nonempty (InjectivePresentation M) := by
  let : EnoughInjectives (SheafOfModules.{1} (coefficientRing E X)) :=
    (moduleInjectives E).enoughInjectives X
  exact EnoughInjectives.presentation M
