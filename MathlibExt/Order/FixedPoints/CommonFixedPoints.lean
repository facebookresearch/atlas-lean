/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Common fixed points of compositions

For two inflationary maps, a fixed point of their composition must be fixed by each map:
the intermediate value is trapped between the starting and final values. Dually, the same
holds for two deflationary maps. For monotone maps on a complete lattice this identifies the
next or previous fixed point of either composition with the corresponding extremal common
fixed point relative to a given seed. The maps need not commute or be idempotent.
-/

@[expose] public section

namespace OrderHom

variable {α : Type*} [PartialOrder α]

/-- A composition of inflationary maps has no fixed points other than their common ones. -/
theorem comp_apply_eq_self_iff_of_inflationary (f g : α →o α)
    (hf : ∀ x, x ≤ f x) (hg : ∀ x, x ≤ g x) (x : α) :
    (f.comp g) x = x ↔ f x = x ∧ g x = x := by
  change f (g x) = x ↔ _
  constructor
  · intro h
    have hgx : g x = x := le_antisymm (calc
      g x ≤ f (g x) := hf (g x)
      _ = x := h) (hg x)
    exact ⟨by simpa only [hgx] using h, hgx⟩
  · rintro ⟨hfx, hgx⟩
    rw [hgx, hfx]

/-- The same characterization for a composition of deflationary maps. -/
theorem comp_apply_eq_self_iff_of_deflationary (f g : α →o α)
    (hf : ∀ x, f x ≤ x) (hg : ∀ x, g x ≤ x) (x : α) :
    (f.comp g) x = x ↔ f x = x ∧ g x = x :=
  comp_apply_eq_self_iff_of_inflationary f.dual g.dual hf hg x

end OrderHom

namespace OrderHom

variable {α : Type*} [CompleteLattice α]

/-- The next fixed point of an inflationary composition is the least common fixed point
of its factors above the seed. -/
theorem isLeast_commonFixed_above (f g : α →o α)
    (hf : ∀ x, x ≤ f x) (hg : ∀ x, x ≤ g x) (a : α) :
    IsLeast {x | a ≤ x ∧ f x = x ∧ g x = x}
      ((f.comp g).nextFixed a ((hg a).trans (hf (g a))) : α) := by
  let h : a ≤ (f.comp g) a := (hg a).trans (hf (g a))
  let z := (f.comp g).nextFixed a h
  change IsLeast _ (z : α)
  refine ⟨⟨(f.comp g).le_nextFixed h,
    (comp_apply_eq_self_iff_of_inflationary f g hf hg _).mp z.property⟩, ?_⟩
  rintro b ⟨hab, hfb, hgb⟩
  let w : Function.fixedPoints (f.comp g) :=
    ⟨b, (comp_apply_eq_self_iff_of_inflationary f g hf hg b).mpr ⟨hfb, hgb⟩⟩
  exact (f.comp g).nextFixed_le h (y := w) hab

/-- The previous fixed point of a deflationary composition is the greatest common fixed point
of its factors below the seed. -/
theorem isGreatest_commonFixed_below (f g : α →o α)
    (hf : ∀ x, f x ≤ x) (hg : ∀ x, g x ≤ x) (a : α) :
    IsGreatest {x | x ≤ a ∧ f x = x ∧ g x = x}
      ((f.comp g).prevFixed a ((hf (g a)).trans (hg a)) : α) := by
  let h : (f.comp g) a ≤ a := (hf (g a)).trans (hg a)
  let z := (f.comp g).prevFixed a h
  change IsGreatest _ (z : α)
  refine ⟨⟨(f.comp g).prevFixed_le h,
    (comp_apply_eq_self_iff_of_deflationary f g hf hg _).mp z.property⟩, ?_⟩
  rintro b ⟨hba, hfb, hgb⟩
  let w : Function.fixedPoints (f.comp g) :=
    ⟨b, (comp_apply_eq_self_iff_of_deflationary f g hf hg b).mpr ⟨hfb, hgb⟩⟩
  exact (f.comp g).le_prevFixed h (y := w) hba

/-- Interchanging the factors does not change the next fixed point above a seed. -/
theorem nextFixed_comp_comm_of_inflationary (f g : α →o α)
    (hf : ∀ x, x ≤ f x) (hg : ∀ x, x ≤ g x) (a : α) :
    ((f.comp g).nextFixed a ((hg a).trans (hf (g a))) : α) =
      ((g.comp f).nextFixed a ((hf a).trans (hg (f a))) : α) := by
  have lhs := isLeast_commonFixed_above f g hf hg a
  have rhs := isLeast_commonFixed_above g f hg hf a
  exact le_antisymm (lhs.2 ⟨rhs.1.1, rhs.1.2.2, rhs.1.2.1⟩)
    (rhs.2 ⟨lhs.1.1, lhs.1.2.2, lhs.1.2.1⟩)

/-- Interchanging the factors does not change the previous fixed point below a seed. -/
theorem prevFixed_comp_comm_of_deflationary (f g : α →o α)
    (hf : ∀ x, f x ≤ x) (hg : ∀ x, g x ≤ x) (a : α) :
    ((f.comp g).prevFixed a ((hf (g a)).trans (hg a)) : α) =
      ((g.comp f).prevFixed a ((hg (f a)).trans (hf a)) : α) := by
  have lhs := isGreatest_commonFixed_below f g hf hg a
  have rhs := isGreatest_commonFixed_below g f hg hf a
  exact le_antisymm (rhs.2 ⟨lhs.1.1, lhs.1.2.2, lhs.1.2.1⟩)
    (lhs.2 ⟨rhs.1.1, rhs.1.2.2, rhs.1.2.1⟩)

end OrderHom
