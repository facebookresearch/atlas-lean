/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! # Visible population ranks under one order-statistic sampling experiment -/

@[expose] public section
namespace RankSlice
open Finset

/-- **A draw contains the reported rank and takes the required numbers on either side of it.**
The positions are named, even when their sorted population values coincide.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The order statistic is local. Defined here. -/
def Reports {n : Nat} (l r : Nat) (S : Finset (Fin n)) (j : Fin n) :=
  j ∈ S ∧ (S ∩ Iio j).card=l ∧ (S ∩ Ioi j).card=r

open scoped Classical in
/-- **The value law recovers exactly the ranks that a sampled order statistic can occupy.**
Each set of $l+r+1$ positions reports the element with $l$ sampled predecessors. The number of
such sets reporting an index is the product of the two binomial choices on either side. For two
sorted populations $x,y$ of size $n$, the cumulative reported counts agree at every threshold
if and only if $x_j=y_j$ for every zero-based index $j$ with $l\le j$ and $j+r<n$; changes
elsewhere that preserve sortedness do not affect the counts. Ties inside the visible part cause
no exception. Read as a uniform draw of $l+r+1$ positions, this needs $l+r+1\le n$; otherwise
there are no draws and all counts are zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite probabilistic
paths. The rank census and sharp visibility are local. Proved here. -/
theorem visibility {n : Nat} (l r : Nat) {A : Type*} [LinearOrder A] (x y : Fin n → A)
    (sx : Monotone x) (sy : Monotone y) :
    let W := (univ : Finset (Fin n)).powersetCard (l+r+1)
    let C := fun (f : Fin n → A) a => (W.filter (fun S => ∃ j,Reports l r S j ∧ f j ≤ a)).card
    (∀ S ∈ W,∃! j,Reports l r S j) ∧
      (∀ j,(W.filter (fun S => Reports l r S j)).card=j.val.choose l*(n-1-j.val).choose r) ∧
      ((∀ a,C x a=C y a) ↔ ∀ j : Fin n,l ≤ j.val → j.val+r < n → x j=y j) := by
  classical
  intro W C
  have idx (S : Finset (Fin n)) (i : S) :
      (S ∩ Iio i.val).card=((S.orderIsoOfFin rfl).symm i).val := by
    let E := S.orderIsoOfFin rfl; let k := E.symm i; rw [←Fin.card_Iio k]
    apply card_bij (fun j m => E.symm ⟨j,(mem_inter.mp m).1⟩)
    · intro j m; apply mem_Iio.mpr; apply E.symm.lt_iff_lt.mpr
      exact (mem_Iio.mp (mem_inter.mp m).2 : j < i.val)
    · intro a ha b hb eq; exact congrArg Subtype.val (E.symm.injective eq)
    · intro j jm; refine ⟨(E j).val,mem_inter.mpr ⟨(E j).property,mem_Iio.mpr ?_⟩,by simp⟩
      change E j < i; have e := E.strictMono (mem_Iio.mp jm)
      simpa only [k,E.apply_symm_apply] using e
  have countSides (S : Finset (Fin n)) {j} (jm : j ∈ S) :
      (S ∩ Iio j).card+(S ∩ Ioi j).card+1=S.card := by
    have eq : insert j ((S ∩ Iio j) ∪ (S ∩ Ioi j))=S := by ext i; simp; grind
    have sep : Disjoint (S ∩ Iio j) (S ∩ Ioi j) := disjoint_left.mpr (by simp; grind)
    have nm : j ∉ (S ∩ Iio j) ∪ (S ∩ Ioi j) := by simp
    have num := congrArg Finset.card eq
    simpa only [card_insert_of_notMem nm,card_union_of_disjoint sep] using num
  have unique (S) (m : S ∈ W) : ∃! j,Reports l r S j := by
    have size := (mem_powersetCard.mp m).2; let k : Fin S.card := ⟨l,by omega⟩
    let j := S.orderIsoOfFin rfl k
    have a := idx S j; have e : ((S.orderIsoOfFin rfl).symm j).val=l := by simp [j,k]
    rw [e] at a; have b := countSides S j.property
    refine ⟨j.val,⟨j.property,a,by omega⟩,?_⟩; rintro u ⟨um,left,_⟩
    have index := idx S ⟨u,um⟩; change (⟨u,um⟩ : S).val=j.val
    apply congrArg Subtype.val; apply (S.orderIsoOfFin rfl).symm.injective
    apply Fin.ext; exact index.symm.trans (left.trans e.symm)
  have fiber (j : Fin n) :
      (W.filter (fun S => Reports l r S j)).card=j.val.choose l*(n-1-j.val).choose r := by
    rw [←Fin.card_Ioi j,←Fin.card_Iio j,←card_powersetCard,←card_powersetCard,←card_product]
    refine card_bij' (fun S _ => (S ∩ Iio j,S ∩ Ioi j))
      (fun p _ => insert j (p.1 ∪ p.2)) ?_ ?_ ?_ ?_
    · intro S m; obtain ⟨_,lc,rc⟩ := (mem_filter.mp m).2
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,lc⟩,
        mem_powersetCard.mpr ⟨inter_subset_right,rc⟩⟩
    · rintro ⟨L,R⟩ m; obtain ⟨lm,rm⟩ := mem_product.mp m
      obtain ⟨ls,lc⟩ := mem_powersetCard.mp lm; obtain ⟨rs,rc⟩ := mem_powersetCard.mp rm
      have left : insert j (L ∪ R) ∩ Iio j=L := by ext i; simp; grind
      have right : insert j (L ∪ R) ∩ Ioi j=R := by ext i; simp; grind
      have c := countSides _ (mem_insert_self j (L ∪ R)); rw [left,right,lc,rc] at c
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,c.symm⟩,
        mem_insert_self ..,by rw [left,lc],by rw [right,rc]⟩
    · intro S m; have has := (mem_filter.mp m).2.1; ext i; simp; grind
    · rintro ⟨L,R⟩ m; obtain ⟨lm,rm⟩ := mem_product.mp m
      have ls := (mem_powersetCard.mp lm).1; have rs := (mem_powersetCard.mp rm).1
      apply Prod.ext <;> ext i <;> simp <;> grind
  have live {j : Fin n} : (∃ S ∈ W,Reports l r S j) ↔ l ≤ j.val ∧ j.val+r < n := by
    have h : (∃ S ∈ W,Reports l r S j) ↔ 0 < (W.filter (fun S => Reports l r S j)).card := by
      rw [card_pos]; exact ⟨fun ⟨S,m,r⟩ => ⟨S,mem_filter.mpr ⟨m,r⟩⟩,
        fun ⟨S,m⟩ => ⟨S,(mem_filter.mp m).1,(mem_filter.mp m).2⟩⟩
    rw [h,fiber]; constructor
    · intro pos; constructor <;> by_contra! bad
      · rw [Nat.choose_eq_zero_of_lt bad,zero_mul] at pos; omega
      · rw [Nat.choose_eq_zero_of_lt (show n-1-j.val < r by omega),mul_zero] at pos; omega
    · rintro ⟨lo,hi⟩; exact Nat.mul_pos (Nat.choose_pos lo) (Nat.choose_pos (by omega))
  refine ⟨unique,fiber,⟨?_,?_⟩⟩
  · intro eq j lo hi
    have order {f g : Fin n → A} (sf : Monotone f) (sg : Monotone g)
        (counts : ∀ a,C f a=C g a) : g j ≤ f j := by
      by_contra! bad; let a := f j
      let F := W.filter (fun S => ∃ i,Reports l r S i ∧ f i ≤ a)
      let G := W.filter (fun S => ∃ i,Reports l r S i ∧ g i ≤ a)
      have inc : G ⊆ F := by
        intro S m; obtain ⟨wm,i,h,le⟩ := mem_filter.mp m
        have lt : i < j := by by_contra! ge; exact bad.not_ge ((sg ge).trans le)
        exact mem_filter.mpr ⟨wm,i,h,sf lt.le⟩
      have same := eq_of_subset_of_card_le inc (show F.card ≤ G.card from (counts a).le)
      obtain ⟨S,m,h⟩ := live.2 ⟨lo,hi⟩
      have fg : S ∈ F := mem_filter.mpr ⟨m,j,h,le_rfl⟩
      obtain ⟨i,rp,good⟩ := (mem_filter.mp (same ▸ fg : S ∈ G)).2
      have ij := (unique S m).unique rp h; rw [ij] at good; exact bad.not_ge good
    exact le_antisymm (order sy sx (fun a => (eq a).symm)) (order sx sy eq)
  · intro eq a; apply congrArg Finset.card; ext S; simp only [mem_filter]
    constructor <;> rintro ⟨m,j,h,v⟩ <;> have bounds := live.1 ⟨S,m,h⟩
    · exact ⟨m,j,h,eq j bounds.1 bounds.2 ▸ v⟩
    · exact ⟨m,j,h,(eq j bounds.1 bounds.2).symm ▸ v⟩

end RankSlice
