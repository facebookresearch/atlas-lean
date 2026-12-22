/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Certifying an exact set using a supplied table of pooled OR queries -/

@[expose] public section
namespace PoolCert
open Finset

/-- **A subfamily of pooled OR rows certifies the target if no other marking matches its answers.**
Candidate markings are unrestricted subsets. Each row reports whether its pool
contains at least one marked item.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies input certificates.
The pooled observation is local. Defined here. -/
def Cert {I J : Type*} [DecidableEq I] (P : J → Finset I) (S : Finset I) (C : Finset J) :=
  ∀ T : Finset I,(∀ j ∈ C,((P j ∩ T).Nonempty ↔ (P j ∩ S).Nonempty)) → T=S

/-- **A negative cover uses only negative rows and covers every item outside the target.**
Rows are identified by their indices, so two identical pools are still distinct rows.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input evidence. The
negative cover is local. Defined here. -/
def Cover {I J : Type*} [DecidableEq I] (P : J → Finset I) (S : Finset I) (Z : Finset J) :=
  (∀ j ∈ Z,P j ∩ S=∅) ∧ ∀ i,i ∉ S → ∃ j ∈ Z,i ∈ P j

/-- **Smallest certificates consist of a minimum negative cover and private positive rows.**
For arbitrary overlapping pools, a certificate needs a row isolating each marked
item among the marked items, as well as negative rows covering every unmarked item.
If the smallest negative cover has size $m$, no certificate has size below $m+|S|$.
At that size, certificates correspond bijectively to a smallest negative cover and
one isolating row per item. A missing private witness makes the product zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives certificate complexity.
The pooled-query factorization is local. Proved here. -/
theorem factor {I J : Type*} [Finite J] [DecidableEq I]
    (P : J → Finset I) (S : Finset I) :
    let neg := fun (j : J) => P j ∩ S=∅
    let priv := fun (i : I) (j : J) => P j ∩ S={i}
    (∀ C,Cert P S C ↔ (∀ x,x ∉ S → ∃ j ∈ C,neg j ∧ x ∈ P j) ∧
      ∀ x ∈ S,∃ j ∈ C,priv x j) ∧
    ∀ m,IsLeast {k | ∃ Z,Cover P S Z ∧ Z.card=k} m →
      (∀ C,Cert P S C → m+S.card ≤ C.card) ∧
      Nat.card {C : Finset J // Cert P S C ∧ C.card=m+S.card}=
        Nat.card {Z : Finset J // Cover P S Z ∧ Z.card=m}*
          ∏ i : S,Nat.card {j : J // priv i j} := by
  classical
  let _ := Fintype.ofFinite J
  intro neg priv
  have test (C) : Cert P S C ↔ (∀ x,x ∉ S → ∃ j ∈ C,neg j ∧ x ∈ P j) ∧
      ∀ x ∈ S,∃ j ∈ C,priv x j := by
    constructor
    · intro yes; constructor
      · intro x out; by_contra! no
        have eq := yes (insert x S) (by
          intro j jm; constructor
          · rintro ⟨b,bm⟩; obtain ⟨p,h⟩ := mem_inter.mp bm; rcases mem_insert.mp h with rfl|sm
            · by_contra empty; exact no j jm (not_nonempty_iff_eq_empty.mp empty) p
            · exact ⟨b,mem_inter.mpr ⟨p,sm⟩⟩
          · rintro ⟨b,bm⟩; obtain ⟨p,q⟩ := mem_inter.mp bm
            exact ⟨b,mem_inter.mpr ⟨p,mem_insert_of_mem q⟩⟩)
        exact out (eq ▸ mem_insert_self ..)
      · intro x xm; by_contra! no
        have eq := yes (S.erase x) (by
          intro j jm; constructor
          · rintro ⟨b,bm⟩; obtain ⟨p,q⟩ := mem_inter.mp bm
            exact ⟨b,mem_inter.mpr ⟨p,(mem_erase.mp q).2⟩⟩
          · rintro ⟨b,bm⟩; by_contra empty; apply no j jm
            ext i; simp only [mem_singleton]; constructor
            · intro m; by_contra ne; apply empty; obtain ⟨pm,sm⟩ := mem_inter.mp m
              exact ⟨i,mem_inter.mpr ⟨pm,mem_erase.mpr ⟨ne,sm⟩⟩⟩
            · rintro rfl; by_cases eq : b=i
              · simpa [eq] using bm
              · exact False.elim (empty ⟨b,mem_inter.mpr ⟨(mem_inter.mp bm).1,
                    mem_erase.mpr ⟨eq,(mem_inter.mp bm).2⟩⟩⟩))
        exact notMem_erase x S (eq.symm ▸ xm)
    · rintro ⟨z,p⟩ T same
      have sub : T ⊆ S := by
        intro i im; by_contra ns; obtain ⟨j,jm,n,pm⟩ := z i ns
        have h := (same j jm).1 ⟨i,mem_inter.mpr ⟨pm,im⟩⟩
        rw [show P j ∩ S=∅ from n] at h; simp at h
      apply Subset.antisymm sub; intro i im; obtain ⟨j,jm,w⟩ := p i im
      have e : P j ∩ S={i} := w; obtain ⟨b,bm⟩ := (same j jm).2 (by rw [e]; simp)
      obtain ⟨pm,tm⟩ := mem_inter.mp bm; have b' : b ∈ P j ∩ S := mem_inter.mpr ⟨pm,sub tm⟩
      rw [e,mem_singleton] at b'; exact b' ▸ tm
  refine ⟨test,?_⟩; intro m low
  let Z := {z : Finset J // Cover P S z ∧ z.card=m}
  let W := (i : ↥S) → {j : J // priv i j}
  let Y := {C : Finset J // Cert P S C ∧ C.card=m+S.card}
  let pos (w : W) := univ.image (fun i => (w i).val)
  have ident (w : W) {i k : S} (e : (w i).val=(w k).val) : i=k := by
    have a := (w i).property; have b := (w k).property; dsimp [priv] at a b
    rw [e,b] at a; exact Subtype.ext (singleton_inj.mp a).symm
  have sz (w : W) : (pos w).card=S.card := by
    rw [show pos w=univ.image (fun i => (w i).val) from rfl,
      card_image_of_injective _ (fun _ _ h => ident w h)]; simp
  have clean {z} (hz : Cover P S z) (w : W) : Disjoint z (pos w) := by
    apply disjoint_left.mpr; intro j jm im; obtain ⟨i,_,rfl⟩ := mem_image.mp im
    have a := hz.1 _ jm; have b := (w i).property; dsimp [priv] at b; simp [a] at b
  have subset (C) (c : Cert P S C) : ∃ z w,Cover P S z ∧ z ∪ pos w ⊆ C := by
    let z := C.filter neg; have h := (test C).1 c
    let w : W := fun i => ⟨(h.2 i i.property).choose,(h.2 i i.property).choose_spec.2⟩
    refine ⟨z,w,⟨fun j jm => (mem_filter.mp jm).2,?_⟩,union_subset (filter_subset ..) ?_⟩
    · intro i ns; obtain ⟨j,jm,n,im⟩ := h.1 i ns; exact ⟨j,mem_filter.mpr ⟨jm,n⟩,im⟩
    · intro j jm; obtain ⟨i,_,rfl⟩ := mem_image.mp jm; exact (h.2 i i.property).choose_spec.1
  have pack (z : Z) (w : W) : Cert P S (z.val ∪ pos w) := by
    apply (test _).2; constructor
    · intro i ns; obtain ⟨j,jm,pm⟩ := z.property.1.2 i ns
      exact ⟨j,mem_union_left _ jm,z.property.1.1 j jm,pm⟩
    · intro i im; let k : S := ⟨i,im⟩
      exact ⟨(w k).val,mem_union_right _ (mem_image_of_mem _ (mem_univ k)),(w k).property⟩
  constructor
  · intro C c; obtain ⟨z,w,h,sub⟩ := subset C c; have a := low.2 ⟨z,h,rfl⟩
    have b := card_le_card sub
    rw [card_union_of_disjoint (clean h w),sz] at b; omega
  · let encode (p : Z × W) : Y := ⟨p.1.val ∪ pos p.2,pack p.1 p.2,by
        rw [card_union_of_disjoint (clean p.1.property.1 p.2),sz,p.1.property.2]⟩
    have recover (z : Z) (w : W) : (z.val ∪ pos w).filter neg=z.val := by
      ext j; simp only [mem_filter,mem_union]; constructor
      · rintro ⟨a|b,n⟩
        · exact a
        · obtain ⟨i,_,rfl⟩ := mem_image.mp b; have e := (w i).property
          dsimp [neg,priv] at n e; simp [n] at e
      · intro jm; exact ⟨Or.inl jm,z.property.1.1 j jm⟩
    have bij : Function.Bijective encode := by
      constructor
      · rintro ⟨z,w⟩ ⟨v,u⟩ e; have eq := congrArg Subtype.val e
        change z.val ∪ pos w=v.val ∪ pos u at eq
        have zv : z=v := Subtype.ext (by rw [←recover z w,eq,recover]); subst v
        have wu : w=u := by
          funext i; apply Subtype.ext
          have h : (w i).val ∈ z.val ∪ pos u :=
            eq ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ i))
          rcases mem_union.mp h with a|b
          · exact False.elim (disjoint_left.mp (clean z.property.1 w) a
              (mem_image_of_mem _ (mem_univ i)))
          · obtain ⟨k,_,e⟩ := mem_image.mp b; have a := (w i).property; have b := (u k).property
            dsimp [priv] at a b; rw [e,a] at b; have ik : i=k := Subtype.ext (singleton_inj.mp b)
            subst k
            exact e.symm
        rw [wu]
      · intro C; obtain ⟨z,w,h,sub⟩ := subset C.val C.property.1
        have lb := low.2 ⟨z,h,rfl⟩; have sc := card_le_card sub
        rw [C.property.2,card_union_of_disjoint (clean h w),sz] at sc
        have zm : z.card=m := by omega
        refine ⟨(⟨z,h,zm⟩,w),Subtype.ext (eq_of_subset_of_card_le sub ?_)⟩
        rw [C.property.2,card_union_of_disjoint (clean h w),sz,zm]
    rw [←Nat.card_congr (Equiv.ofBijective encode bij)]
    simp [Z,W,Nat.card_eq_fintype_card,Fintype.card_pi]

end PoolCert
