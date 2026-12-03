/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Tree.Suslin
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Branching trees and antichains

A full-size chain in a tree of regular height has cofinal ranks. If every node splits, the
minimal nodes incompatible with the chain form an antichain whose ranks are also cofinal.
This gives the branching criterion used in the construction of a Suslin tree from diamond.

Source: J. D. Monk, *Notes on Set Theory*, Proposition 22.8 (July 22, 2024),
<https://euclid.colorado.edu/~monkd/full.pdf>.
-/

public section

namespace MetaMathlibExt

open Cardinal Ordinal Set

universe u

/-- If every node of a tree of regular height `κ` has two incomparable strict extensions and
all its antichains have size less than `κ`, then it is a `κ`-Suslin tree. -/
theorem IsTreeAt.isSuslinTreeAt_of_splits {κ : Cardinal.{u}} {α : Type u} [PartialOrder α]
    [WellFoundedLT α] (hT : IsTreeAt κ α) (hκ : κ.IsRegular)
    (hsplit : ∀ a : α, ∃ x y : α, a < x ∧ a < y ∧ ¬ x ≤ y ∧ ¬ y ≤ x)
    (hsmall : ∀ A : Set α, IsAntichain (· ≤ ·) A → #A < κ) : IsSuslinTreeAt κ α := by
  classical
  refine ⟨⟨hT, ?_⟩, hsmall⟩
  intro C hC
  by_contra! hlarge
  have hbound (a : α) : WellFounded.rank (· < ·) a < κ.ord := by
    obtain ⟨b, hb, he⟩ := hT.2.1 a
    change WellFounded.rank (· < ·) a = b at he
    rwa [he]
  let ρ (a : α) : κ.ord.ToType :=
    Ordinal.ToType.mk ⟨WellFounded.rank (· < ·) a, hbound a⟩
  have hρ : StrictMono ρ := fun _ _ h =>
    Ordinal.ToType.mk.strictMono (WellFounded.rank_lt_of_rel h)
  have comp {a b : α} (ha : a ∈ C) (hb : b ∈ C) : a ≤ b ∨ b ≤ a := by
    by_cases he : a = b
    · exact Or.inl he.le
    · exact hC ha hb he
  have hCof : IsCofinal (range (fun a : C => ρ a)) := by
    intro q
    by_contra h
    let f (c : C) : Iio q := ⟨ρ c, lt_of_not_ge fun hqc => h ⟨ρ c, ⟨c, rfl⟩, hqc⟩⟩
    have hi : Function.Injective f := by
      intro a b hfb
      apply Subtype.ext
      have hr : ρ a = ρ b := congrArg Subtype.val hfb
      by_contra hne
      rcases comp a.property b.property with h | h
      · exact (hρ (lt_of_le_of_ne h hne)).ne hr
      · exact (hρ (lt_of_le_of_ne h (Ne.symm hne))).ne hr.symm
    have hseg0 : #(Iio q) < #(κ.ord.ToType) := Cardinal.mk_Iio_lt q (by
      rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    have hseg : #(Iio q) < κ := hseg0.trans_eq (Cardinal.mk_ord_toType κ)
    exact hlarge.not_gt ((Cardinal.mk_le_of_injective hi).trans_lt hseg)
  let bad (x : α) := ∃ c ∈ C, ¬ x ≤ c ∧ ¬ c ≤ x
  let A : Set α := {x | bad x ∧ ∀ y < x, ¬ bad y}
  have hA : IsAntichain (· ≤ ·) A := by
    intro x hx y hy hne hxy
    exact hy.2 x (lt_of_le_of_ne hxy hne) hx.1
  have not_bad {x c : α} (hc : c ∈ C) (hx : x ≤ c) : ¬ bad x := by
    rintro ⟨d, hd, hxd, hdx⟩
    rcases comp hc hd with hcd | hdc
    · exact hxd (hx.trans hcd)
    · rcases eq_or_lt_of_le hx with rfl | hx'
      · exact hdx hdc
      · rcases eq_or_lt_of_le hdc with rfl | hd'
        · exact hxd hx
        · have hne : x ≠ d := fun he => hxd he.le
          exact (hT.1 c hx' hd' hne).elim hxd hdx
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have offshoot (a : α) : ∃ z, a < z ∧ bad z := by
    obtain ⟨x, y, hax, hay, hxy, hyx⟩ := hsplit a
    obtain ⟨t, ht⟩ := exists_gt (max (ρ x) (ρ y))
    obtain ⟨_, ⟨c, rfl⟩, htc⟩ := hCof t
    have hcx : ¬ (c : α) ≤ x := fun h =>
      ((le_max_left _ _).trans_lt (ht.trans_le htc)).not_ge (hρ.monotone h)
    have hcy : ¬ (c : α) ≤ y := fun h =>
      ((le_max_right _ _).trans_lt (ht.trans_le htc)).not_ge (hρ.monotone h)
    by_cases hxc : x ≤ (c : α)
    · refine ⟨y, hay, c, c.property, ?_, hcy⟩
      intro hyc
      have hne : x ≠ y := fun he => hxy he.le
      exact (hT.1 c (lt_of_le_not_ge hxc hcx) (lt_of_le_not_ge hyc hcy) hne).elim hxy hyx
    · exact ⟨x, hax, c, c.property, hxc, hcx⟩
  have minimal (z : α) : bad z → ∃ y ≤ z, y ∈ A := by
    refine (wellFounded_lt (α := α)).induction
      (C := fun a => bad a → ∃ y ≤ a, y ∈ A) z ?_
    intro z ih hz
    by_cases h : ∃ x < z, bad x
    · obtain ⟨x, hxz, hxb⟩ := h
      obtain ⟨y, hyx, hy⟩ := ih x hxz hxb
      exact ⟨y, hyx.trans hxz.le, hy⟩
    · exact ⟨z, le_rfl, hz, fun x hx hb => h ⟨x, hx, hb⟩⟩
  have hACof : IsCofinal (range (fun a : A => ρ a)) := by
    intro q
    obtain ⟨_, ⟨c, rfl⟩, hqc⟩ := hCof q
    obtain ⟨z, hcz, hzb⟩ := offshoot c
    obtain ⟨y, hyz, hy⟩ := minimal z hzb
    have hnyc : ¬ y ≤ (c : α) := fun h => not_bad c.property h hy.1
    have hcy : (c : α) ≤ y := by
      rcases eq_or_lt_of_le hyz with rfl | hyz'
      · exact hcz.le
      · exact (hT.1 z hcz hyz' (fun h => hnyc h.symm.le)).resolve_right hnyc
    exact ⟨ρ y, ⟨⟨y, hy⟩, rfl⟩, hqc.trans (hρ.monotone hcy)⟩
  have hCard : κ ≤ #A := calc
    κ = Order.cof κ.ord.ToType := ((Ordinal.cof_toType _).trans hκ.cof_ord).symm
    _ ≤ #(range (fun a : A => ρ a)) := Order.cof_le hACof
    _ ≤ #A := Cardinal.mk_range_le
  exact (hsmall A hA).not_ge hCard

end MetaMathlibExt

end
