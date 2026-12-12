/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Possible successor ranks of one named input in a monotone transition row -/

@[expose] public section
namespace MobileRow
open Finset

/-- **Every letter's successor in the new row must be at least its previous successor.**
A permutation of the row's entries preserves the total number at each rank. Letters
that previously had the same successor are still distinguished by name.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite-state transition tables. The feasibility predicate is local. Defined here. -/
def Fits {I : Type*} (floor row : I → Nat) (p : Equiv.Perm I) := ∀ i,floor i≤row (p i)

/-- **A named letter can reach an occupied rank exactly when no intervening prefix is saturated.**
Start from a feasible assignment on a finite alphabet. A target must occur in the
row and meet the letter's own lower bound. At every smaller cut at or above that
bound, more letters must be eligible than there are assigned ranks below or at the
cut. No individual assignments or ticket orderings have to be counted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic transitions. The named-letter mobility test is local. Proved here. -/
theorem possible {I : Type*} [Fintype I] (floor row : I → Nat) (ok : ∀ i, floor i ≤ row i)
    (a : I) (b : Nat) :
    (∃ p : Equiv.Perm I,Fits floor row p ∧ row (p a)=b) ↔
      (∃ j,row j=b) ∧ floor a≤b ∧ ∀ t,floor a≤t → t<b →
        (univ.filter (fun i => row i≤t)).card<(univ.filter (fun i => floor i≤t)).card := by
  classical
  let L := fun t => univ.filter (fun i => floor i≤t)
  let D := fun (p : Equiv.Perm I) t => univ.filter (fun i => row (p i)≤t)
  have sub p (h : Fits floor row p) t : D p t ⊆ L t := fun i m =>
    mem_filter.mpr ⟨mem_univ _,(h i).trans (mem_filter.mp m).2⟩
  have card (p : Equiv.Perm I) t : (D p t).card=(D (Equiv.refl I) t).card := by
    apply card_equiv p; intro i; change (i ∈ univ.filter (fun x => row (p x)≤t)) ↔
      p i ∈ univ.filter (fun x => row x≤t); simp
  have exchange p (h : Fits floor row p) j (u : floor a≤row (p j)) (v : floor j≤row (p a)) :
      Fits floor row ((Equiv.swap a j).trans p) := by
    intro i; dsimp only [Equiv.trans_apply]; by_cases ia : i=a
    · subst i; simpa using u
    · by_cases ij : i=j; · subst i; simpa using v
      simpa [Equiv.swap_apply_def,ia,ij] using h i
  constructor
  · rintro ⟨p,h,eq⟩; refine ⟨⟨p a,eq⟩,eq ▸ h a,?_⟩; intro t lo hi
    change (D (Equiv.refl I) t).card<(L t).card; rw [←card p t]
    apply card_lt_card; apply (ssubset_iff_of_subset (sub p h t)).2
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,lo⟩,fun am => hi.not_ge (eq ▸ (mem_filter.mp am).2)⟩
  · rintro ⟨⟨j,jb⟩,ab,slack⟩
    let P := (univ : Finset (Equiv.Perm I)).filter (Fits floor row)
    have idm : Equiv.refl I ∈ P := mem_filter.mpr ⟨mem_univ _,ok⟩
    let V := P.image (fun p => row (p a)); have pos : V.Nonempty := ⟨_,mem_image_of_mem _ idm⟩
    let top := V.max' pos; obtain ⟨p,pm,pt⟩ := mem_image.mp (max'_mem V pos)
    change row (p a)=top at pt
    have good : Fits floor row p := (mem_filter.mp pm).2
    have large : b≤top := by
      by_contra! tooSmall; have lo : floor a≤top := pt ▸ good a
      have gap : (D p top).card<(L top).card := by rw [card]; exact slack top lo tooSmall
      obtain ⟨x,xl,xd⟩ := exists_mem_notMem_of_card_lt_card gap
      have high : top<row (p x) := lt_of_not_ge (fun h => xd (mem_filter.mpr ⟨mem_univ _,h⟩))
      let q := (Equiv.swap a x).trans p
      have qm : q ∈ P := mem_filter.mpr ⟨mem_univ _,exchange p good x (lo.trans high.le)
        (by rw [pt]; exact (mem_filter.mp xl).2)⟩
      have limit : row (q a)≤top := le_max' V _ (mem_image_of_mem _ qm)
      have qa : q a=p x := by simp [q]
      rw [qa] at limit; omega
    let x := p.symm j; have xp : row (p x)=b := by simpa [x] using jb
    refine ⟨(Equiv.swap a x).trans p,exchange p good x (by rw [xp]; exact ab) ?_,by simpa using xp⟩
    rw [pt]; exact (good x).trans (xp.symm ▸ large)

end MobileRow
