/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for Kourovka Notebook Problem 6.53

Compute the production shift difference in both directions on noncommuting values, and check the
Frobenius predicate for the rotation subgroup and a reflection subgroup of the dihedral group of
order six.
-/

namespace MathlibExtTest.GroupTheory.FrobeniusKernelComplementKourovka6Problem53

open DihedralGroup
open scoped Pointwise
open MathlibExt.GroupTheory.FrobeniusGroupShared (IsFrobeniusGroup)
open MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted

private abbrev D := DihedralGroup 3

-- The reflection at index zero and the rotation at index two give a step function with
-- values 1, s, and rs in that order. In particular, reversing the recurrence changes its value.
private def u (i : ℤ) : D :=
  if i < 0 then 1 else if i < 2 then sr 0 else r 1 * sr 0

example :
    (Int.mulShiftDifference 1 u 0, Int.mulShiftDifference 1 u 1,
      Int.mulShiftDifference 1 u 2, Int.mulShiftDifference 1 u 3) = (sr 0, 1, r 1, 1) := by
  simp only [Int.mulShiftDifference_apply]
  decide

example :
    (Int.mulShiftDifference (-1) u (-1), Int.mulShiftDifference (-1) u 0,
      Int.mulShiftDifference (-1) u 1, Int.mulShiftDifference (-1) u 2) = (sr 0, 1, r 2, 1) := by
  simp only [Int.mulShiftDifference_apply]
  decide

local instance : NeZero (3 : ℕ) := ⟨by decide⟩

example : ∀ a b : D,
    let s : D → ℤ → D := Pi.mulSingle (M := fun _ : ℤ => D) 0
    ((s a * s b) (-1), (s a * s b) 0, (s a * s b) 1) = (1, a * b, 1) := by decide

example : ∀ a b : D,
    let s : D → ℤ → D := Pi.mulSingle (M := fun _ : ℤ => D) 0
    s a 0 = s b 0 ↔ a = b := by decide

private def rotations : List D := [1, r 1, r 2]
private def complement : List D := [1, sr 0]

private def subgroupOfList (s : List D) (hone : (1 : D) ∈ s)
    (hmul : ∀ x y : D, x ∈ s → y ∈ s → x * y ∈ s)
    (hinv : ∀ x : D, x ∈ s → x⁻¹ ∈ s) : Subgroup D where
  carrier := {x | x ∈ s}
  one_mem' := hone
  mul_mem' := hmul _ _
  inv_mem' := hinv _

private def F : Subgroup D := subgroupOfList rotations (by decide) (by decide) (by decide)
private def H : Subgroup D := subgroupOfList complement (by decide) (by decide) (by decide)

example : IsFrobeniusGroup F H := by
  apply IsFrobeniusGroup.of_unique_kernel_conjugator
  · have h : ∀ x g : D, x ∈ rotations → g * x * g⁻¹ ∈ rotations := by decide
    exact ⟨fun x hx g => h x g hx⟩
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · refine disjoint_iff_inf_le.mpr fun x hx => Subgroup.mem_bot.mpr ?_
      exact (by decide : ∀ x : D, x ∈ rotations → x ∈ complement → x = 1) x hx.1 hx.2
    · refine Set.eq_univ_of_forall fun x => Set.mem_mul.mpr ?_
      exact (by decide : ∀ x : D, ∃ f ∈ rotations, ∃ h ∈ complement, f * h = x) x
  · rw [Subgroup.ne_bot_iff_exists_ne_one]
    exact ⟨⟨r 1, (by decide : r 1 ∈ rotations)⟩, fun h =>
      (by decide : (r 1 : D) ≠ 1) (congrArg Subtype.val h)⟩
  · rw [Subgroup.ne_bot_iff_exists_ne_one]
    exact ⟨⟨sr 0, (by decide : sr 0 ∈ complement)⟩, fun h =>
      (by decide : (sr 0 : D) ≠ 1) (congrArg Subtype.val h)⟩
  · let candidates (x : D) := rotations.filter fun f => decide (f⁻¹ * x * f ∈ complement)
    have hcount : ∀ x : D, x ∉ rotations → (candidates x).length = 1 := by decide
    intro x hx
    obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp (hcount x hx)
    have hmem : f ∈ candidates x := by rw [hf]; simp
    obtain ⟨hfrot, hfc⟩ := List.mem_filter.mp hmem
    have hfc' : f⁻¹ * x * f ∈ complement := of_decide_eq_true hfc
    refine ⟨⟨f, hfrot⟩, hfc', fun g hg => Subtype.ext ?_⟩
    change g.val⁻¹ * x * g.val ∈ complement at hg
    have hmem' : g.val ∈ candidates x := List.mem_filter.mpr ⟨g.property, decide_eq_true hg⟩
    rw [hf] at hmem'
    exact List.mem_singleton.mp hmem'

example : everyGroupEmbedsInFrobeniusKernel := everyGroupEmbedsInFrobeniusKernel_holds

end MathlibExtTest.GroupTheory.FrobeniusKernelComplementKourovka6Problem53
