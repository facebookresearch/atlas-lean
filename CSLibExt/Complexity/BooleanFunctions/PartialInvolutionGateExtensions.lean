/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Completing a partially observed self-inverse gate -/

@[expose] public section
namespace InvExtend
open Finset Function

/-- **A completion is self-inverse and agrees with the prescribed values on all tested inputs.**
The untested values of the specification carry no information.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, finite Boolean gate tables, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite input tables.
The gate completion is local. Defined here. -/
def Fits {I : Type*} (S : Finset I) (g h : I → I) := Involutive h ∧ ∀ i ∈ S,h i=g i

/-- **The untouched configurations carry exactly the free involution in a completed table.**
On a finite set, tested inputs must have distinct outputs, and every tested output that is itself a
tested input must point back to its partner. These conditions suffice. Writing $U$
for the complement of the tested inputs and their reported outputs, every involution
on $U$ extends uniquely to the whole table. A compatible table is uniquely determined
exactly when at most one configuration is untouched.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, finite Boolean gate tables, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite configurations.
The extension and uniqueness results are local. Proved here. -/
theorem classify {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (g : I → I) :
    let U := (S ∪ S.image g)ᶜ
    let ok := Set.InjOn g (↑S) ∧ ∀ i ∈ S,g i ∈ S → g (g i)=i
    ((∃ h,Fits S g h) ↔ ok) ∧ (ok →
      Nonempty ({h : I → I // Fits S g h} ≃ {p : U → U // Involutive p}) ∧
      ((∃! h,Fits S g h) ↔ U.card≤1)) := by
  classical
  intro U ok
  have forced h (fit : Fits S g h) i (im : i ∈ S) : h (g i)=i := by rw [←fit.2 i im,fit.1]
  have preserve h (fit : Fits S g h) i (m : i ∈ U) : h i ∈ U := by
    simp only [U,mem_compl,mem_union,mem_image,not_or,not_exists,not_and] at m ⊢
    constructor
    · intro bad; exact m.2 (h i) bad (by rw [←fit.2 (h i) bad,fit.1])
    · intro j jm e; have back := congrArg h e; rw [forced h fit j jm,fit.1] at back
      exact m.1 (back ▸ jm)
  let restrict' (h : {h : I → I // Fits S g h}) : {p : U → U // Involutive p} :=
    ⟨fun i => ⟨h.val i,preserve h.val h.property i i.property⟩,
      fun i => Subtype.ext (h.property.1 i)⟩
  have inject : Injective restrict' := by
    intro h k e; apply Subtype.ext; funext i; by_cases m : i ∈ U
    · exact congrArg Subtype.val (congrFun (congrArg Subtype.val e) ⟨i,m⟩)
    · have in' : i ∈ S ∪ S.image g := by simpa only [U,mem_compl,not_not] using m
      rcases mem_union.mp in' with yes|yes
      · exact (h.property.2 _ yes).trans (k.property.2 _ yes).symm
      · obtain ⟨j,jm,rfl⟩ := mem_image.mp yes
        exact (forced _ h.property _ jm).trans (forced _ k.property _ jm).symm
  have inverse (good : ok) (p : {p : U → U // Involutive p}) : ∃ h,restrict' h=p := by
    let h (i : I) := if m : i ∈ U then (p.val ⟨i,m⟩).val else if i ∈ S then g i else
      if e : ∃ j ∈ S,g j=i then e.choose else i
    have outside i (m : i ∈ S ∪ S.image g) : i ∉ U := by simpa only [U,mem_compl,not_not] using m
    have yes i (im : i ∈ S) : h i=g i := by simp [h,outside i (mem_union_left _ im),im]
    have no i (im : i ∈ S) : h (g i)=i := by
      by_cases s : g i ∈ S; · rw [yes _ s,good.2 i im s]
      have ex : ∃ j ∈ S,g j=g i := ⟨i,im,rfl⟩
      have notU := outside _ (mem_union_right _ (mem_image_of_mem g im))
      simpa only [h,dite_eq_right notU,ite_eq_right s,dite_eq_left ex] using
        (good.1 ex.choose_spec.1 im ex.choose_spec.2)
    have free i (m : i ∈ U) : h i=(p.val ⟨i,m⟩).val := by simp [h,m]
    have fit : Fits S g h := by
      refine ⟨?_,yes⟩; intro i; by_cases m : i ∈ U
      · rw [free i m,free _ (p.val ⟨i,m⟩).property]; exact congrArg Subtype.val (p.property ⟨i,m⟩)
      · have in' : i ∈ S ∪ S.image g := by simpa only [U,mem_compl,not_not] using m
        rcases mem_union.mp in' with s|s
        · rw [yes _ s,no _ s]
        · obtain ⟨j,jm,rfl⟩ := mem_image.mp s; rw [no _ jm,yes _ jm]
    refine ⟨⟨h,fit⟩,Subtype.ext ?_⟩; funext i; apply Subtype.ext; exact free i i.property
  constructor
  · constructor
    · rintro ⟨h,fit⟩; refine ⟨?_,?_⟩
      · intro i im j jm e; exact fit.1.injective (by rw [fit.2 i im,fit.2 j jm,e])
      · intro i im jm; exact (fit.2 _ jm).symm.trans (forced _ fit _ im)
    · intro good; obtain ⟨h,_⟩ := inverse good ⟨id,fun _ => rfl⟩; exact ⟨h,h.property⟩
  · intro good; let E := Equiv.ofBijective restrict' ⟨inject,inverse good⟩
    refine ⟨⟨E⟩,?_⟩; constructor
    · rintro ⟨h,fit,unique⟩; apply card_le_one.mpr; intro i im j jm
      let a : U := ⟨i,im⟩; let b : U := ⟨j,jm⟩; let sw := Equiv.swap a b
      have inv : Involutive sw := fun x => Equiv.swap_apply_self ..
      obtain ⟨u,ue⟩ := inverse good ⟨sw,inv⟩; obtain ⟨v,ve⟩ := inverse good ⟨id,fun _ => rfl⟩
      have eq : v=u := Subtype.ext ((unique _ v.property).trans (unique _ u.property).symm)
      have e := ve.symm.trans ((congrArg restrict' eq).trans ue)
      have point := congrFun (congrArg Subtype.val e) a
      simpa [sw,a,b] using congrArg Subtype.val point
    · intro small; obtain ⟨h,_⟩ := inverse good ⟨id,fun _ => rfl⟩
      refine ⟨h,h.property,?_⟩; intro v fit; change (⟨v,fit⟩ : {f // Fits S g f}).val=h.val
      apply congrArg Subtype.val
      apply inject; apply Subtype.ext; funext i; apply Subtype.ext
      exact card_le_one.mp small _ (restrict' ⟨v,fit⟩ |>.val i).property
        _ ((restrict' h).val i).property

end InvExtend
