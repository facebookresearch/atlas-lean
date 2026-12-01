/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Frobenius
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for Kourovka Notebook Problem 6.53

Compute the delta embedding and two shift differences with noncommuting values. Independently
check the kernel and complement conditions on the six elements of the dihedral group of order six.
-/

namespace MathlibExtTest.GroupTheory.FrobeniusKernelComplementKourovka6Problem53

open DihedralGroup
open MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted

private abbrev D := DihedralGroup 3

-- The reflection at index zero and the rotation at index two give a step function with
-- values 1, s, and rs in that order. In particular, reversing the recurrence changes its value.
private def u (i : ℤ) : D :=
  if i < 0 then 1 else if i < 2 then sr 0 else r 1 * sr 0

example :
    (u 0 * (u (-1))⁻¹, u 1 * (u 0)⁻¹, u 2 * (u 1)⁻¹, u 3 * (u 2)⁻¹) =
      (sr 0, 1, r 1, 1) := by decide

example :
    (u (-1) * (u 0)⁻¹, u 0 * (u 1)⁻¹, u 1 * (u 2)⁻¹, u 2 * (u 3)⁻¹) =
      (sr 0, 1, r 2, 1) := by decide

local instance : NeZero (3 : ℕ) := ⟨by decide⟩

example : ∀ a b : D,
    let s : D → ℤ → D := Pi.mulSingle (M := fun _ : ℤ => D) 0
    ((s a * s b) (-1), (s a * s b) 0, (s a * s b) 1) = (1, a * b, 1) := by decide

example : ∀ a b : D,
    let s : D → ℤ → D := Pi.mulSingle (M := fun _ : ℤ => D) 0
    s a 0 = s b 0 ↔ a = b := by decide

private def rotations : List D := [1, r 1, r 2]
private def complement : List D := [1, sr 0]

example : ∀ x g : D, x ∈ rotations → g * x * g⁻¹ ∈ rotations := by decide

example : ∀ x : D, x ∈ rotations → x ∈ complement → x = 1 := by decide

example : ∀ g : D, ∃ f h : D, f ∈ rotations ∧ h ∈ complement ∧ f * h = g := by decide

example : r 1 ∈ rotations ∧ (r 1 : D) ≠ 1 ∧ sr 0 ∈ complement ∧ (sr 0 : D) ≠ 1 := by decide

example : ∀ g h : D, g ∉ complement → h ∈ complement → g * h * g⁻¹ ∈ complement → h = 1 := by
  decide

example : ∀ x : D,
    (x ∈ rotations ∧ x ≠ 1) ↔ ∀ g h : D, h ∈ complement → g * h * g⁻¹ ≠ x := by decide

example : everyGroupEmbedsInFrobeniusKernel := everyGroupEmbedsInFrobeniusKernel_holds

end MathlibExtTest.GroupTheory.FrobeniusKernelComplementKourovka6Problem53
