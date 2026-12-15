/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DisjointnessDiameter

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- The smallest nonempty pair universe already distinguishes the two diameter values.
example : (diameterGadget (∅ : Finset (Fin 1 × Fin 1)) univ).ediam = 2 := by
  simpa using diameter_decides_disjointness (by decide : 0 < 1) ∅ univ

example : (diameterGadget ({(0,0)} : Finset (Fin 1 × Fin 1)) {(0,0)}).ediam = 3 := by
  simpa using diameter_decides_disjointness (by decide : 0 < 1) {(0,0)} {(0,0)}
