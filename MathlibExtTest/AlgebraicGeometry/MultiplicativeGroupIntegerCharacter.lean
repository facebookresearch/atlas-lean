/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MultiplicativeGroupIntegerCharacter

open CategoryTheory MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open WantedExt.AlgebraicGeometry.EquivariantCharacterSourcesWanted

private noncomputable def idCharacter : Character Gm := { map := 𝟙 Gm }

-- Even though the weight is extracted noncomputably, the identity character has weight one.
example : (actual_integer_character idCharacter).weight = 1 := by
  apply gmUnit_exponent_injective
  simpa [idCharacter] using (actual_integer_character idCharacter).normalized.symm
