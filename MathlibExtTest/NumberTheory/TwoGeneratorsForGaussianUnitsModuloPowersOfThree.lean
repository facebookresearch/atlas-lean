/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoGeneratorsForGaussianUnitsModuloPowersOfThree

open MetaMathlibExt Ideal

example : Nat.card (GaussianInt ⧸ span {(3:GaussianInt)^3})ˣ=648 := by
  obtain ⟨_,_,_,_,_,_,_,C,_⟩ :=
    two_explicit_generators_for_gaussian_units_modulo_every_power_of_three 2
  exact C
