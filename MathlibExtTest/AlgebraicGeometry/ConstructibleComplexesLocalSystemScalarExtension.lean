/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleScalarExtension
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Tests for scalar extension of finite-rank local systems -/

namespace MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesLocalSystemScalarExtension

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted

local notation "Z" => TopCat.of ℝ
local notation "F" =>
  Functor.obj (constantSheaf (Opens.grothendieckTopology Z) (ModuleCat ℚ)) (ModuleCat.of ℚ ℚ)

-- The rational constant sheaf is a finite-rank local system before extension.
example : IsFiniteRankLocalSystem ℚ Z F :=
  isFiniteRankLocalSystem_constantSheaf ℚ Z (ModuleCat.of ℚ ℚ)

-- Independently identify the real sheaf as constant on a finite-dimensional module.
example : IsFiniteRankLocalSystem ℝ Z ((scalarExtension ℚ ℝ Z).obj F) := by
  let V := ModuleCat.of ℚ ℚ
  let W := (ModuleCat.extendScalars (algebraMap ℚ ℝ)).obj V
  let : FiniteDimensional ℝ W := Module.Finite.base_change ℚ ℝ V
  exact localSystem_of_iso ℝ Z _ _ ((scalarExtensionConstantIso ℚ ℝ Z).app V).symm
    (isFiniteRankLocalSystem_constantSheaf ℝ Z W)

-- A client need only supply local triviality over the original coefficient field.
example : IsFiniteRankLocalSystem ℝ Z ((scalarExtension ℚ ℝ Z).obj F) :=
  scalarExtension_localSystem ℚ ℝ Z F
    (isFiniteRankLocalSystem_constantSheaf ℚ Z (ModuleCat.of ℚ ℚ))

end MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesLocalSystemScalarExtension
