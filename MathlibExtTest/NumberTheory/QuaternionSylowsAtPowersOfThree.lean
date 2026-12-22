/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternionSylowsAtPowersOfThree

open Matrix MetaMathlibExt
open scoped MatrixGroups

-- At level nine the two counts are 27 and 81.
example : Nat.card (Sylow 2 (SL(2, ZMod 9))) = 27 ∧
    Nat.card (Sylow 2 (GL (Fin 2) (ZMod 9))) = 81 := by
  obtain ⟨s, g, _⟩ := lifting_quaternion_sylow_subgroups_through_all_powers_of_three 1
  exact ⟨s, g⟩
