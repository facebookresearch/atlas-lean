/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63ExistsDenseTorsionFreeNotLocallyCyclicHolds
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

namespace MathlibExtTest.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63ExistsDenseTorsionFreeNotLocallyCyclicHolds

open MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

-- The group of the theorem is nontrivial, as every subgroup of a trivial group is cyclic.
example : ∃ (G : Type) (_ : Group G), IsMulTorsionFree G ∧ IsDense G ∧ Nontrivial G := by
  obtain ⟨G, _, h1, h2, h3⟩ := existsDenseTorsionFreeNotLocallyCyclic_holds
  refine ⟨G, inferInstance, h1, h2, ?_⟩
  by_contra hG
  rw [not_nontrivial_iff_subsingleton] at hG
  exact h3 fun s => inferInstance

-- It has a finitely generated subgroup that is not cyclic.
example : ∃ (G : Type) (_ : Group G) (s : Finset G),
    IsMulTorsionFree G ∧ IsDense G ∧ ¬ IsCyclic (Subgroup.closure (s : Set G)) := by
  obtain ⟨G, _, h1, h2, h3⟩ := existsDenseTorsionFreeNotLocallyCyclic_holds
  obtain ⟨s, hs⟩ := not_forall.mp h3
  exact ⟨G, inferInstance, s, h1, h2, hs⟩

-- In `ℤ`, the trivial subgroup is isolated, but `2ℤ` is not: `1 + 1 ∈ 2ℤ` while `1 ∉ 2ℤ`.
example : IsIsolated (⊥ : Subgroup (Multiplicative ℤ)) := by
  intro x n hn hx
  rw [Subgroup.mem_bot] at hx ⊢
  have h : (n : ℤ) * x.toAdd = 0 := by
    simpa using congrArg Multiplicative.toAdd hx
  have : x.toAdd = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · omega
    · exact h
  simpa using congrArg Multiplicative.ofAdd this

example : ¬ IsIsolated (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) := by
  intro h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (h (Multiplicative.ofAdd 1) 2 two_pos (Subgroup.mem_zpowers_iff.mpr ⟨1, rfl⟩))
  have := congrArg Multiplicative.toAdd hk
  simp at this
  omega

-- `ℤ` is dense but locally cyclic, so the last condition excludes it.
example : IsDense (Multiplicative ℤ) ∧ IsLocallyCyclic (Multiplicative ℤ) := by
  refine ⟨fun H hH => ?_, fun s => inferInstance⟩
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  have hx0 : x.toAdd ≠ 0 := fun h => hx1 (Subtype.ext (Multiplicative.toAdd.injective (by simpa)))
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ H := by
    refine hH _ x.toAdd.natAbs (Int.natAbs_pos.mpr hx0) ?_
    rcases Int.natAbs_eq x.toAdd with h | h
    · convert hx using 1
      exact Multiplicative.toAdd.injective (by simp [← h])
    · convert H.inv_mem hx using 1
      exact Multiplicative.toAdd.injective (by simp; omega)
  rw [Subgroup.eq_top_iff']
  intro y
  convert H.zpow_mem h1 y.toAdd using 1
  exact Multiplicative.toAdd.injective (by simp)

-- `ℤ × ℤ` is torsion-free but not dense: the first factor is an isolated subgroup.
example : IsMulTorsionFree (Multiplicative (ℤ × ℤ)) ∧ ¬ IsDense (Multiplicative (ℤ × ℤ)) := by
  refine ⟨inferInstance, fun h => ?_⟩
  let H : Subgroup (Multiplicative (ℤ × ℤ)) :=
    { carrier := {x | x.toAdd.2 = 0}
      mul_mem' := by
        intro a b ha hb
        simp_all
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp_all }
  have hiso : IsIsolated H := by
    intro x n hn hx
    change (x ^ n).toAdd.2 = 0 at hx
    change x.toAdd.2 = 0
    have hx' : (n : ℤ) * x.toAdd.2 = 0 := by simpa using hx
    rcases mul_eq_zero.mp hx' with h | h
    · omega
    · exact h
  rcases h H hiso with h | h
  · have : Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ∈ H := by simp [H]
    rw [h, Subgroup.mem_bot] at this
    simpa using congrArg (fun x => x.toAdd.1) this
  · have : Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ∈ H := h ▸ Subgroup.mem_top _
    simp [H] at this

-- `ZMod 2 × ZMod 2` is dense, as every square is `1`, but it is not torsion-free.
example : IsDense (Multiplicative (ZMod 2 × ZMod 2)) ∧
    ¬ IsMulTorsionFree (Multiplicative (ZMod 2 × ZMod 2)) := by
  have hsq : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by
    have h2 : ∀ a : ZMod 2, 2 * a = 0 := by decide
    intro x
    apply Multiplicative.toAdd.injective
    simp [Prod.ext_iff, h2]
  refine ⟨fun H hH => Or.inr ?_, fun h => ?_⟩
  · rw [Subgroup.eq_top_iff']
    exact fun x => hH x 2 two_pos (by rw [hsq]; exact H.one_mem)
  · have key := isMulTorsionFree_iff_not_isOfFinOrder.mp h
    refine key (a := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) (fun h1 => ?_)
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hsq _⟩)
    simpa using congrArg (fun x => x.toAdd.1) h1

end MathlibExtTest.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63ExistsDenseTorsionFreeNotLocallyCyclicHolds
