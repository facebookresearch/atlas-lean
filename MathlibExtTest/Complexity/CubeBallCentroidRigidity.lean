/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeBallCentroidRigidity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example (n k : ℕ) (A : Finset (Finset (Fin n))) :
    let B := fun z : Finset (Fin n) => univ.filter fun x : Finset (Fin n) => (x ∆ z).card≤k
    let L := fun A : Finset (Finset (Fin n)) => ∑ i : Fin n,|∑ x∈A,if i∈x then (1:ℝ) else -1|
    A.card=(B ∅).card → (∀ z,A≠B z) → L A<L (B ∅) := by
  intro B L sz no; obtain ⟨gap,crit⟩ := (cube_ball_centroid_rigidity n k).2 A sz
  have le : L A≤L (B ∅) := by
    apply sub_nonneg.mp; exact (Nat.cast_nonneg _).trans gap
  exact lt_of_le_of_ne le (fun eq => by obtain ⟨z,h⟩ := crit.mp eq; exact no z h)
