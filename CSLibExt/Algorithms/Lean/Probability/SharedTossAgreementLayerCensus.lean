/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Counting pairs of exact-budget randomized rules on a shared toss vector -/

@[expose] public section
namespace CoinOverlap
open Finset

/-- **A head-count layer contains precisely the named subsets of heads of the required size.**
An $n$-toss transcript is represented by the set of positions showing heads.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The layer representation is local. Defined here. -/
def layer (n : Nat) (k : Fin (n + 1)) := (univ : Finset (Fin n)).powersetCard k.val

/-- **Shared acceptance reports have an exact multiplicity within and across head-count layers.**
Keep the first rule fixed. Specify how many transcripts the second rule accepts in
each layer and how many it accepts jointly with the first. In each layer, choose the
joint cells among the first successes and the remaining new successes among its
failures. All layer choices can be combined simultaneously. The overlap counts give
the joint success probability at any independent toss bias.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
computations. The common-transcript census is local. Proved here. -/
theorem census (n : Nat) (F : Finset (Finset (Fin n))) (m h : Fin (n + 1) → Nat) :
    let L := layer n
    let A := fun k => L k ∩ F
    let B := fun k => L k \ F
    let choices := fun k => ((L k).powerset).filter (fun C => C.card=m k ∧ (C ∩ F).card=h k)
    let rules := Fintype.piFinset choices
    rules.card=∏ k,(if h k≤m k then (A k).card.choose (h k)*(B k).card.choose (m k-h k) else 0) ∧
      (rules.Nonempty ↔ ∀ k,h k≤m k ∧ h k≤(A k).card ∧ m k-h k≤(B k).card) ∧
      ∀ C ∈ rules,∀ p : ℚ,(∑ k,∑ H ∈ C k ∩ F,p^H.card*(1-p)^(n-H.card))=
        ∑ k,(h k:ℚ)*p^k.val*(1-p)^(n-k.val) := by
  classical
  intro L A B choices rules
  have count k (le : h k≤m k) :
      (choices k).card=(A k).card.choose (h k)*(B k).card.choose (m k-h k) := by
    let T := ((A k).powersetCard (h k)) ×ˢ ((B k).powersetCard (m k-h k))
    have info {z} (m : z ∈ T) := mem_product.mp m
    have inv {z : Finset (Finset (Fin n)) × Finset (Finset (Fin n))} (ok : z ∈ T) :
        (z.1 ∪ z.2) ∩ F=z.1 ∧ (z.1 ∪ z.2) \ F=z.2 := by
      obtain ⟨l,r⟩ := info ok
      have a := (mem_powersetCard.mp l).1; have b := (mem_powersetCard.mp r).1
      constructor <;> ext x <;> simp only [mem_union,mem_inter,mem_sdiff] <;>
        constructor <;> intro v <;> grind
    have eq : choices k=T.image (fun z => z.1 ∪ z.2) := by
      ext C; constructor
      · intro cm; obtain ⟨sub,sz,ov⟩ := mem_filter.mp cm; have inL := mem_powerset.mp sub
        apply mem_image.mpr; refine ⟨(C ∩ F,C \ F),mem_product.mpr ⟨?_,?_⟩,?_⟩
        · exact mem_powersetCard.mpr ⟨inter_subset_inter_right inL,ov⟩
        · have c := card_sdiff_add_card_inter C F
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff inL Subset.rfl,by dsimp only; omega⟩
        · ext x; simp
      · intro cm; obtain ⟨z,zm,rfl⟩ := mem_image.mp cm
        obtain ⟨al,sz⟩ := mem_powersetCard.mp (info zm).1
        obtain ⟨br,sr⟩ := mem_powersetCard.mp (info zm).2
        have dis : Disjoint z.1 z.2 := disjoint_left.mpr
          (fun _ l r => (mem_sdiff.mp (br r)).2 (mem_inter.mp (al l)).2)
        exact mem_filter.mpr
          ⟨mem_powerset.mpr (union_subset (al.trans inter_subset_left) (br.trans sdiff_subset)),
          by rw [card_union_of_disjoint dis,sz,sr]; omega,by rw [(inv zm).1,sz]⟩
    rw [eq,card_image_of_injOn (fun x xm y ym eq => Prod.ext
      (by simpa only [(inv xm).1,(inv ym).1] using congrArg (· ∩ F) eq)
      (by simpa only [(inv xm).2,(inv ym).2] using congrArg (· \ F) eq)),
      card_product,card_powersetCard,card_powersetCard]
  have case' k : (choices k).card=if h k≤m k then
       (A k).card.choose (h k)*(B k).card.choose (m k-h k) else 0 := by
    split_ifs with l; · exact count k l
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro C cm
    obtain ⟨_,s,t⟩ := mem_filter.mp cm
    have v := card_le_card (inter_subset_left (s₁:=C) (s₂:=F)); omega
  have total : rules.card=∏ k,
      (if h k≤m k then (A k).card.choose (h k)*(B k).card.choose (m k-h k) else 0) := by
    rw [Fintype.card_piFinset]; exact prod_congr rfl (fun k _ => case' k)
  refine ⟨total,?_,?_⟩
  · rw [←card_ne_zero,total,prod_ne_zero_iff]; simp only [mem_univ,true_implies]
    apply forall_congr'; intro k
    by_cases le : h k≤m k <;> simp [le,Nat.choose_ne_zero_iff,not_or]
  · intro C cm p; apply sum_congr rfl; intro k _
    obtain ⟨m,_,eq⟩ := mem_filter.mp (Fintype.mem_piFinset.mp cm k)
    have sub := mem_powerset.mp m
    have term H (hm : H ∈ C k ∩ F) : p^H.card*(1-p)^(n-H.card)=p^k.val*(1-p)^(n-k.val) := by
      have e := (mem_powersetCard.mp (sub (mem_inter.mp hm).1)).2; rw [e]
    rw [sum_congr rfl term,sum_const,nsmul_eq_mul,eq]; ring

end CoinOverlap
