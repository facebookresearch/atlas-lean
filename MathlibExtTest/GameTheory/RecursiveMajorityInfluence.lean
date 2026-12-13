/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RecursiveMajorityInfluence
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.RecursiveMajorityInfluence

open MathlibExt.GameTheory.RecursiveMajority BooleanCube Finset

-- At height zero, the sole coordinate is always pivotal.
example : boolInfluence (fun x => cubeVal (root 0 x)) 0 = 1 := by
  simpa only [pow_zero] using boolInfluence_root 0 0

-- A direct count on all eight inputs, independent of the general probability formula.
example : (univ.filter fun x : BoolCube 3 => root 1 x ≠ root 1 (flipCoord x 1)).card = 4 := by
  decide

-- Four positive leaves out of nine can win: two of the three child majorities are positive.
private def fourVotes (i : Fin 9) : Bool := decide (i.val ∈ [0, 1, 3, 4])

example : root 2 fourVotes = true ∧ root 2 (flipCoord fourVotes 4) = false ∧
    root 2 (flipCoord fourVotes 2) = true := by decide

-- The influence formula also applies to the last leaf, not just the first branch.
example : boolInfluence (fun x => cubeVal (root 2 x)) 8 = 1 / 4 := by
  rw [boolInfluence_root]
  norm_num

end MathlibExtTest.GameTheory.RecursiveMajorityInfluence
