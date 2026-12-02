/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Tree.Aronszajn

@[expose] public section

/-!
# The tree property

An infinite cardinal has the tree property if there is no Aronszajn tree at that cardinal.
Equivalently, every tree of that height with smaller levels has a chain of size the height.
The upper bound on the size of a chain comes from the injection that assigns each node its rank.

## References

* J. D. Monk, *Notes on Set Theory*, 22 July 2024, Chapter 26, definition preceding Lemma 26.6,
  <https://euclid.colorado.edu/~monkd/full.pdf>.
-/

namespace MetaMathlibExt

open Cardinal

universe u

/-- **Tree property.** An infinite cardinal `κ` has the tree property if there is no
`κ`-Aronszajn tree. -/
def HasTreeProperty (κ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ ∀ (α : Type u) [PartialOrder α] [WellFoundedLT α], ¬ IsAronszajnTreeAt κ α

variable {κ : Cardinal.{u}} {α : Type u} [PartialOrder α] [WellFoundedLT α]

/-- The cardinality of a chain in a `κ`-tree is at most `κ`. -/
theorem IsTreeAt.chain_mk_le (h : IsTreeAt κ α) {C : Set α} (hC : IsChain (· ≤ ·) C) : #C ≤ κ := by
  have hrank (x : α) : WellFounded.rank (· < ·) x < κ.ord := by
    obtain ⟨a, ha, hx⟩ := h.2.1 x
    change WellFounded.rank (· < ·) x = a at hx
    exact hx.symm ▸ ha
  let f (x : C) : κ.ord.ToType := Ordinal.ToType.mk ⟨WellFounded.rank (· < ·) x.1, hrank x.1⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hr : WellFounded.rank (· < ·) a.1 = WellFounded.rank (· < ·) b.1 :=
      congrArg Subtype.val (Ordinal.ToType.mk.injective hab)
    apply Subtype.ext
    by_contra hne
    rcases hC a.2 b.2 hne with hle | hle
    · exact (WellFounded.rank_lt_of_rel (lt_of_le_of_ne hle hne)).ne hr
    · exact (WellFounded.rank_lt_of_rel (lt_of_le_of_ne hle (Ne.symm hne))).ne hr.symm
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_le_of_injective hf

/-- A `κ`-tree is not Aronszajn exactly when it has a chain of cardinality `κ`. -/
theorem IsTreeAt.not_isAronszajnTreeAt_iff (h : IsTreeAt κ α) :
    ¬ IsAronszajnTreeAt κ α ↔ ∃ C : Set α, IsChain (· ≤ ·) C ∧ #C = κ := by
  classical
  constructor
  · intro hn
    by_contra hc
    apply hn
    refine ⟨h, fun C hC => lt_of_le_of_ne (h.chain_mk_le hC) ?_⟩
    exact fun heq => hc ⟨C, hC, heq⟩
  · rintro ⟨C, hC, heq⟩ hn
    exact (hn.2 C hC).ne heq

/-- **Tree property in terms of chains.** A cardinal `κ` has the tree property exactly when it is
infinite and every `κ`-tree has a chain of cardinality `κ`. -/
theorem hasTreeProperty_iff (κ : Cardinal.{u}) :
    HasTreeProperty κ ↔ ℵ₀ ≤ κ ∧
      ∀ (α : Type u) [PartialOrder α] [WellFoundedLT α],
        IsTreeAt κ α → ∃ C : Set α, IsChain (· ≤ ·) C ∧ #C = κ := by
  constructor
  · rintro ⟨hκ, h⟩
    exact ⟨hκ, fun α _ _ ht => ht.not_isAronszajnTreeAt_iff.mp (h α)⟩
  · rintro ⟨hκ, h⟩
    exact ⟨hκ, fun α _ _ ha => (ha.1.not_isAronszajnTreeAt_iff.mpr (h α ha.1)) ha⟩

/-- A `κ`-tree at a cardinal with the tree property has a chain of cardinality `κ`. -/
theorem HasTreeProperty.exists_chain (h : HasTreeProperty κ) (ht : IsTreeAt κ α) :
    ∃ C : Set α, IsChain (· ≤ ·) C ∧ #C = κ :=
  (hasTreeProperty_iff κ).mp h |>.2 α ht

end MetaMathlibExt

end
