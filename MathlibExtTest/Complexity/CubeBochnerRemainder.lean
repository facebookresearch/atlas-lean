/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeBochnerRemainder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 1 → ℝ) (x : BoolCube 1) :
    let D := fun (h : BoolCube 1 → ℝ) i z => h (flipCoord z i)-h z
    let L := fun h z => (∑ i,D h i z)/2
    let G := fun h g z => (∑ i,D h i z*D g i z)/4
    L (G f f) x/2-G f (L f) x=G f f x := by
  intro D L G
  exact (cube_bochner_remainder f x).2.2.mpr (fun i j ne => (ne (Subsingleton.elim i j)).elim)
