/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.HammersleyWelsh

/-!
# The connective constant of the honeycomb lattice equals √(2 + √2)
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

theorem criticalActivity_inv : criticalActivity⁻¹ = Real.sqrt (2 + Real.sqrt 2) := by
  sorry

theorem connectiveConstant_eq : connectiveConstant = Real.sqrt (2 + Real.sqrt 2) := by
  sorry

end Combinatorics.HoneycombSAW
