/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.WeightOneLiftOverCompletion

open Polynomial MetaMathlibExt.WeightOneLiftOverCompletion

/-- The reversed characteristic polynomial of a `2 × 2` matrix commutes with `ℤ → ZMod 5`. -/
example (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.map (Int.castRingHom (ZMod 5))).charpolyRev = M.charpolyRev.map (Int.castRingHom _) :=
  charpolyRev_map_fin_two _ M
