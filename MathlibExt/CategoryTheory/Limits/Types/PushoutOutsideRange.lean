/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Points outside an attaching image in a pushout of types

For maps f : S → X₁ and g : S → X₂, a point of X₂ outside the image of g
is identified neither with another point of X₂ nor with a point of X₁ in
any pushout of the span. The actual pushout maps and all point
coordinates are retained, with no injectivity assumption on either leg.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Limits.Types

variable {S X₁ X₂ : Type u} {f : S ⟶ X₁} {g : S ⟶ X₂}

private theorem pushout_rel_notMem_range_invariant
    {x : X₂} (hx : x ∉ Set.range g) {a b : X₁ ⊕ X₂}
    (hab : Relation.EqvGen (Pushout.Rel f g) a b) :
    a = Sum.inr x ↔ b = Sum.inr x := by
  induction hab with
  | rel a b hab =>
      rcases hab with ⟨s⟩
      constructor
      · intro hbad
        cases hbad
      · intro hbad
        have : g s = x := Sum.inr.inj hbad
        exact (hx ⟨s, this⟩).elim
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pushout_inr_injectiveOn_compl_range_aux
    {x y : X₂} (hx : x ∉ Set.range g)
    (h : Pushout.inr f g x = Pushout.inr f g y) : x = y := by
  have hEqv : Relation.EqvGen (Pushout.Rel f g)
      (Sum.inr x) (Sum.inr y) := Quot.eqvGen_exact h
  have hyx : Sum.inr y = Sum.inr x :=
    (pushout_rel_notMem_range_invariant hx hEqv).mp rfl
  exact Sum.inr.inj hyx.symm

private theorem pushout_inl_ne_inr_of_notMem_range_aux
    {z : X₁} {x : X₂} (hx : x ∉ Set.range g) :
    Pushout.inl f g z ≠ Pushout.inr f g x := by
  intro h
  have hEqv : Relation.EqvGen (Pushout.Rel f g)
      (Sum.inl z) (Sum.inr x) := Quot.eqvGen_exact h
  have hbad : Sum.inl z = Sum.inr x := (pushout_rel_notMem_range_invariant hx hEqv).mpr rfl
  cases hbad

/-- For maps `f : S → X₁` and `g : S → X₂`, let `c` be a colimiting pushout cocone
of their span. If `x ∈ X₂` does not lie in the image of `g`, then
`c.inr(x) = c.inr(y)` implies `x = y` for every `y ∈ X₂`. The condition
on the second point `y` is unrestricted. -/
theorem pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit
    {c : PushoutCocone f g} (hc : IsColimit c)
    {x y : X₂} (hx : x ∉ Set.range g) (hxy : c.inr x = c.inr y) : x = y := by
  let e : c ≅ Pushout.cocone f g :=
    IsColimit.uniqueUpToIso hc (Pushout.isColimitCocone f g)
  have hcanonical : Pushout.inr f g x = Pushout.inr f g y := by
    convert! congrArg e.hom.hom hxy
    · exact ConcreteCategory.congr_hom (e.hom.w WalkingSpan.right).symm x
    · exact ConcreteCategory.congr_hom (e.hom.w WalkingSpan.right).symm y
  exact pushout_inr_injectiveOn_compl_range_aux hx hcanonical

/-- For a colimiting pushout cocone of `f : S → X₁` and `g : S → X₂`, a point
`x ∈ X₂` outside the image of `g` has image distinct from the image of
every `z ∈ X₁`: `c.inl(z) ≠ c.inr(x)`. -/
theorem pushoutCocone_inl_ne_inr_of_notMem_range_of_isColimit
    {c : PushoutCocone f g} (hc : IsColimit c)
    {z : X₁} {x : X₂} (hx : x ∉ Set.range g) : c.inl z ≠ c.inr x := by
  intro hzx
  let e : c ≅ Pushout.cocone f g :=
    IsColimit.uniqueUpToIso hc (Pushout.isColimitCocone f g)
  have hcanonical : Pushout.inl f g z = Pushout.inr f g x := by
    convert! congrArg e.hom.hom hzx
    · exact ConcreteCategory.congr_hom (e.hom.w WalkingSpan.left).symm z
    · exact ConcreteCategory.congr_hom (e.hom.w WalkingSpan.right).symm x
  exact pushout_inl_ne_inr_of_notMem_range_aux (f := f) (g := g) hx hcanonical

/-- For a colimiting pushout cocone of `f : S → X₁` and `g : S → X₂`, the right
inclusion is injective on the complement of the image of `g` in `X₂`.
No injectivity assumption is imposed on either map of the original span. -/
theorem pushoutCocone_inr_injectiveOn_compl_range_of_isColimit
    {c : PushoutCocone f g} (hc : IsColimit c) :
    Set.InjOn c.inr (Set.range g)ᶜ := by
  intro x hx y _ hxy
  exact pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit hc hx hxy

/-- Equality on the unattached part of the right summand is reflected by a Type pushout.

This is the snake-case interface used by the existing topological pushout module. -/
theorem pushoutCocone_inr_eq_inr_of_not_mem_range_of_isColimit
    {c : PushoutCocone f g} (hc : IsColimit c)
    {x y : X₂} (hx : x ∉ Set.range g) (hxy : c.inr x = c.inr y) : x = y :=
  pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit hc hx hxy

/-- A point in the unattached part of the right summand cannot meet the left summand. -/
theorem pushoutCocone_inl_ne_inr_of_not_mem_range_of_isColimit
    {c : PushoutCocone f g} (hc : IsColimit c)
    {z : X₁} {x : X₂} (hx : x ∉ Set.range g) : c.inl z ≠ c.inr x :=
  pushoutCocone_inl_ne_inr_of_notMem_range_of_isColimit hc hx

end CategoryTheory.Limits.Types
