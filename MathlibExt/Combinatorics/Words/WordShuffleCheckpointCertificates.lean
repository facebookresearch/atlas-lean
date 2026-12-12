/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Minimal cursor checkpoints for a two-word weave -/

@[expose] public section
namespace WeaveCheck
open Finset

/-- **The first-stream cursor identifies the two input prefixes used after each output clock.**
A step either advances that cursor and reads the next left letter, or keeps it and
reads the next right letter. Both streams must be fully consumed by the terminal clock.
Only cursor values through the output length affect validity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, ordered word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed words. The tagged weave is defined locally. Defined here. -/
def Valid {A : Type*} (x y w : List A) (f : Nat → Nat) :=
  f 0=0 ∧ f w.length=x.length ∧ x.length+y.length=w.length ∧ ∀ t < w.length,
    (f (t+1)=f t+1 ∧ f t < x.length ∧ x[f t]?=w[t]?) ∨
    (f (t+1)=f t ∧ t-f t < y.length ∧ y[t-f t]?=w[t]?)

private theorem pierce (L : Finset (Nat × Nat)) (ordered : ∀ z ∈ L, z.1 ≤ z.2) :
    ∃ F : Finset (Nat × Nat),F ⊆ L ∧
      (∀ a ∈ F,∀ b ∈ F,a≠b → a.2 < b.1 ∨ b.2 < a.1) ∧
      ∀ z ∈ L,∃ a ∈ F,z.1 ≤ a.2 ∧ a.2 ≤ z.2 := by
  classical
  suffices h : ∀ n,∀ S : Finset (Nat × Nat),S.card=n → (∀ z ∈ S,z.1 ≤ z.2) →
      ∃ F ⊆ S,(∀ a ∈ F,∀ b ∈ F,a≠b → a.2 < b.1 ∨ b.2 < a.1) ∧
        ∀ z ∈ S,∃ a ∈ F,z.1 ≤ a.2 ∧ a.2 ≤ z.2 by
    exact h _ L rfl ordered
  intro n; induction n using Nat.strong_induction_on with | ind n rec =>
    intro S len ord; by_cases emp : S.Nonempty
    · obtain ⟨e,em,least⟩ := exists_min_image S Prod.snd emp
      let R := S.filter (fun z => e.2 < z.1)
      have sub : R ⊆ S := filter_subset ..
      have ne : e ∉ R := fun m => (not_lt_of_ge (ord e em)) (mem_filter.mp m).2
      have lt : R.card < n := by
        rw [←len]; apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
        intro eq; exact ne (eq ▸ em)
      obtain ⟨F,fs,dis,hit⟩ := rec _ lt R rfl (fun z m => ord z (sub m))
      refine ⟨insert e F,insert_subset em (fs.trans sub),?_,?_⟩
      · intro a am b bm diff
        rcases mem_insert.mp am with rfl|a' <;> rcases mem_insert.mp bm with rfl|b'
        · contradiction
        · exact Or.inl (mem_filter.mp (fs b')).2
        · exact Or.inr (mem_filter.mp (fs a')).2
        · exact dis _ a' _ b' diff
      · intro z zm; by_cases past : e.2 < z.1
        · obtain ⟨a,am,b⟩ := hit z (mem_filter.mpr ⟨zm,past⟩); exact ⟨a,mem_insert_of_mem am,b⟩
        · exact ⟨e,mem_insert_self ..,by omega,least z zm⟩
    · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp emp]⟩

/-- **Minimum checkpoint count equals the maximum number of disjoint ambiguous clock intervals.**
An ambiguous interval is an internal closed clock range on which another valid weave
can differ, while agreeing everywhere outside. Checkpoints suffice exactly if they
meet every such interval. A minimum set can be chosen at the right endpoints of a
pairwise disjoint family of ambiguous intervals, which certifies its optimality.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, ordered word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered streams. The checkpoint duality is local. Proved here. -/
theorem checkpoints {A : Type*} (x y w : List A) (f : Nat → Nat) (ok : Valid x y w f) :
    let n := w.length
    let amb := fun l r => 0 < l ∧ l ≤ r ∧ r < n ∧ ∃ g,Valid x y w g ∧
      (∀ i ≤ n,i < l ∨ r < i → g i=f i) ∧ ∃ i ≤ n,g i≠f i
    let cert := fun (C : Finset Nat) => ∀ g,Valid x y w g → (∀ i ∈ C,g i=f i) →
      ∀ i ≤ n,g i=f i
    (∀ C ⊆ Ioo 0 n,cert C ↔ ∀ l r,amb l r → ∃ i ∈ C,l ≤ i ∧ i ≤ r) ∧
    ∃ C ⊆ Ioo 0 n,cert C ∧ IsLeast {k | ∃ D ⊆ Ioo 0 n,cert D ∧ D.card=k} C.card ∧
      ∃ F : Finset (Nat × Nat),(∀ z ∈ F,amb z.1 z.2) ∧ F.card=C.card ∧
        ∀ a ∈ F,∀ b ∈ F,a≠b → a.2 < b.1 ∨ b.2 < a.1 := by
  classical
  intro n amb cert
  have test (C : Finset Nat) (inside : C ⊆ Ioo 0 n) : cert C ↔
      ∀ l r,amb l r → ∃ i ∈ C,l ≤ i ∧ i ≤ r := by
    constructor
    · intro yes l r ⟨_,_,_,g,vg,agree,i,lim,diff⟩; by_contra! no
      apply diff (yes g vg (fun j jm => agree j (mem_Ioo.mp (inside jm)).2.le (by
        have := no j jm; omega)) i lim)
    · intro hit g vg sameOn i lim; by_contra diff
      let marks := insert 0 (insert n C)
      have localEq (j) (m : j ∈ marks) : g j=f j := by
        rcases mem_insert.mp m with rfl|m
        · exact vg.1.trans ok.1.symm
        · rcases mem_insert.mp m with rfl|m
          · exact vg.2.1.trans ok.2.1.symm
          · exact sameOn _ m
      have early : 0 < i := by
        by_contra! z; have e : i=0 := by omega
        exact diff (localEq i (by simp [marks,e]))
      have late : i < n := by
        by_contra! z; have e : i=n := by omega
        exact diff (localEq i (by simp [marks,e]))
      let L := marks.filter (· < i); let R := marks.filter (i < ·)
      obtain ⟨a,am,last⟩ := exists_max_image L id ⟨0,by simp [L,marks,early]⟩
      obtain ⟨b,bm,first⟩ := exists_min_image R id ⟨n,by simp [R,marks,late]⟩
      obtain ⟨ma,ai⟩ := mem_filter.mp am; obtain ⟨mb,ib⟩ := mem_filter.mp bm
      have bound : b ≤ n := first n (by simp [R,marks,late])
      have ea := localEq a ma; have eb := localEq b mb
      let alt (t) := if a < t ∧ t < b then g t else f t
      have valid : Valid x y w alt := by
        refine ⟨by simp [alt,ok.1],by simp [alt,show ¬n < b by omega,n,ok.2.1],ok.2.2.1,?_⟩
        intro t tn; by_cases inner : a ≤ t ∧ t < b
        · have p (u) (u1 : a ≤ u) (u2 : u ≤ b) : alt u=g u := by
            dsimp [alt]; split_ifs with h
            · rfl
            · rcases (by omega : u=a ∨ u=b) with rfl|rfl <;> grind
          rw [p t inner.1 inner.2.le,p (t+1) (by omega) (by omega)]; exact vg.2.2.2 t tn
        · have p (u) (h : u ≤ a ∨ b ≤ u) : alt u=f u := by simp [alt,show ¬(a < u ∧ u < b) by omega]
          rw [p t (by omega),p (t+1) (by omega)]; exact ok.2.2.2 t tn
      have bad : amb (a+1) (b-1) := ⟨by omega,by omega,by omega,alt,valid,
        by intro t _ h; simp [alt,show ¬(a < t ∧ t < b) by omega],
        i,lim,by simpa [alt,ai,ib] using diff⟩
      obtain ⟨j,jm,lo,hi⟩ := hit _ _ bad; have mm : j ∈ marks := by simp [marks,jm]
      rcases lt_trichotomy j i with ji|rfl|ij
      · have := last j (mem_filter.mpr ⟨mm,ji⟩); dsimp at this; omega
      · exact diff (sameOn _ jm)
      · have := first j (mem_filter.mpr ⟨mm,ij⟩); dsimp at this; omega
  let S := ((range n) ×ˢ (range n)).filter (fun z => amb z.1 z.2)
  have sm (l r) : (l,r) ∈ S ↔ amb l r := by simp [S,amb]; grind
  obtain ⟨F,sub,dis,hit⟩ := pierce S (fun z zm => ((sm ..).1 zm).2.1)
  let C := F.image Prod.snd
  have inside : C ⊆ Ioo 0 n := by
    intro i im; obtain ⟨z,m,rfl⟩ := mem_image.mp im; have a := (sm ..).1 (sub m)
    exact mem_Ioo.mpr ⟨a.1.trans_le a.2.1,a.2.2.1⟩
  have works := (test C inside).2 (fun l r h => by
    obtain ⟨a,m,e⟩ := hit (l,r) ((sm ..).2 h); exact ⟨a.2,mem_image_of_mem _ m,e⟩)
  have lower (D : Finset Nat) (d : D ⊆ Ioo 0 n) (c : cert D) : F.card ≤ D.card := by
    have pick (z) (m : z ∈ F) := (test D d).1 c z.1 z.2 ((sm ..).1 (sub m))
    let choose (z) := if m : z ∈ F then (pick z m).choose else 0
    have val (z) (m : z ∈ F) : choose z=(pick z m).choose := dite_eq_left m
    apply card_le_card_of_injOn choose
    · intro z m; rw [val z m]; exact (pick z m).choose_spec.1
    · intro a am b bm eq; change choose a=choose b at eq
      have ma : a ∈ F := am; have mb : b ∈ F := bm; rw [val a ma,val b mb] at eq
      by_contra ne; have u := (pick a ma).choose_spec.2; have v := (pick b mb).choose_spec.2
      rcases dis a ma b mb ne with h|h <;> omega
  have sizes : F.card=C.card := le_antisymm (lower C inside works) card_image_le
  refine ⟨test,C,inside,works,⟨⟨C,inside,works,rfl⟩,?_⟩,F,fun z m => (sm ..).1 (sub m),sizes,dis⟩
  rintro _ ⟨D,d,c,rfl⟩; exact sizes ▸ lower D d c

end WeaveCheck
