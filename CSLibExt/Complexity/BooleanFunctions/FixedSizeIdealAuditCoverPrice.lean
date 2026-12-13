/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Repeated membership audits of a fixed-size ideal -/

@[expose] public section
namespace IdealAudit
open Finset

/-- **A configuration contains every prerequisite of each selected site.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies bit queries. The
prerequisite-constrained domain is local. Defined here. -/
def closed {I : Type*} [PartialOrder I] (A : Finset I) := ∀ y ∈ A, ∀ x ≤ y,x ∈ A

/-- **A legal boundary exchange replaces one present site by one absent site.**
For a closed configuration the inward site must be minimal in the complement,
the outward site maximal in the configuration, and neither may require the other.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies bit queries. The
one-exchange relation is local. Defined here. -/
def exchange {I : Type*} [PartialOrder I] [DecidableEq I] (A : Finset I) (x y : I) :=
  x ∈ A ∧ y ∉ A ∧ closed (insert y (A.erase x))

/-- **A different same-size ideal disagrees on the two sites of a legal exchange.**
Thus arbitrary repeated readings give distance at least a prescribed separation
from every rival exactly when the two endpoint multiplicities meet the bound
at every legal exchange. In particular separation above twice a lie budget
certifies the secret without requiring a reliable reading at any one site.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input probes. The
nearest-exchange criterion is local. Proved here. -/
theorem nearest {I : Type*} [Fintype I] [PartialOrder I] [DecidableEq I] (A : Finset I)
    (base : closed A) (m : I → Nat) (k : Nat) :
    (∀ B : Finset I,closed B → B.card=A.card → B≠A →
      k≤∑ i,if (i ∈ A ↔ i ∈ B) then 0 else m i) ↔
      ∀ x y,exchange A x y → k≤m x+m y := by
  classical
  constructor
  · intro all x y edge; obtain ⟨xa,ya,ok⟩:=edge
    let B:=insert y (A.erase x); have ne : x≠y := fun e => ya (e ▸ xa)
    have yout : y ∉ A.erase x := fun h => ya (mem_of_mem_erase h)
    have card : B.card=A.card := by simp [B,card_insert_of_notMem yout,card_erase_of_mem xa];
                                    have :=card_pos.mpr ⟨x,xa⟩; omega
    have diff : B≠A := fun h => ya (h ▸ mem_insert_self _ _)
    have cost i : (if (i ∈ A ↔ i ∈ B) then 0 else m i)=
        (if i=x then m x else 0)+(if i=y then m y else 0) := by
      by_cases ix : i=x <;> by_cases iy : i=y <;> simp_all [B]
    simpa [cost,sum_add_distrib] using all B ok card diff
  · intro edges B good sz diff
    have missing : ¬A⊆B := fun h => diff (eq_of_subset_of_card_le h sz.le).symm
    have added : ¬B⊆A := fun h => diff (eq_of_subset_of_card_le h sz.ge)
    obtain ⟨j,jm⟩:=sdiff_nonempty.mpr missing; obtain ⟨i,im⟩:=sdiff_nonempty.mpr added
    obtain ⟨x,_,mx⟩:=(A \ B).exists_le_maximal jm
    have dual : ∃ y : I,y ∈ B \ A ∧ ∀ w ∈ B \ A,w≤y → y≤w := by
      obtain ⟨y,_,my⟩:=@Finset.exists_le_maximal Iᵒᵈ _ i (B \ A) im
      exact ⟨y,my.1,fun _ m h => my.2 m h⟩
    obtain ⟨y,ym,minimal⟩:=dual
    obtain ⟨xa,xb⟩:=mem_sdiff.mp mx.1; obtain ⟨yb,ya⟩:=mem_sdiff.mp ym
    have neq : x≠y := fun e => ya (e ▸ xa)
    have ok : closed (insert y (A.erase x)) := by
      intro v vm w wv; rcases mem_insert.mp vm with rfl|vm
      · by_cases wy : w=v; · exact wy ▸ mem_insert_self _ _
        have wb:=good v yb w wv; have wa : w ∈ A := by
          by_contra no; exact wy (le_antisymm wv (minimal _ (mem_sdiff.mpr ⟨wb,no⟩) wv))
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => xb (e ▸ wb),wa⟩)
      · obtain ⟨vx,va⟩:=mem_erase.mp vm; have wa:=base v va w wv
        apply mem_insert_of_mem; apply mem_erase.mpr; refine ⟨?_,wa⟩; rintro rfl
        have vb : v ∉ B := fun vb => xb (good v vb w wv)
        exact vx (le_antisymm (mx.2 (mem_sdiff.mpr ⟨va,vb⟩) wv) wv)
    have small:=edges x y ⟨xa,ya,ok⟩
    let d:=fun (i : I) => if (i ∈ A ↔ i ∈ B) then 0 else m i
    have less : (∑ i ∈ ({x,y}:Finset I),d i)≤∑ i,d i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    apply le_trans _ less
    calc k ≤ m x+m y := small
         _ = ∑ i ∈ ({x,y}:Finset I),d i := by
           have key := sum_pair (f:=d) neq
           have xx : ¬(x ∈ A ↔ x ∈ B) := fun z => xb (z.mp xa)
           have yy : ¬((y : I) ∈ A ↔ (y : I) ∈ B) := fun z => ya (z.mpr yb)
           calc m x+m y = d x+d y := by simp only [d,ite_eq_right xx,ite_eq_right yy]
                _ = _ := key.symm

/-- **Repeated audits cost exactly the separation times a cheapest single boundary cover.**
Each site can have its own nonnegative price. From any feasible repetition
schedule extract a set hitting every legal exchange whose price, multiplied by
the required separation, does not exceed the schedule expense. Conversely a
cover queried at the prescribed multiplicity attains that product exactly.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input probes. The
exact price under fixed-cardinality dependencies is local. Proved here. -/
theorem price {I : Type*} [Fintype I] [PartialOrder I] [DecidableEq I] (A : Finset I)
    (ok : closed A) (w : I → Nat) (k : Nat) (pos : 0 < k) (B : Nat) :
    (∃ m : I → Nat,(∀ X : Finset I,closed X → X.card=A.card → X≠A →
      k≤∑ i,if (i ∈ A ↔ i ∈ X) then 0 else m i) ∧ (∑ i,w i*m i)≤B) ↔
      ∃ C : Finset I,(∀ x y,exchange A x y → x ∈ C ∨ y ∈ C) ∧ k*(∑ i ∈ C,w i)≤B := by
  classical
  constructor
  · rintro ⟨m,safe,cost⟩; have edge:=(nearest A ok m k).1 safe
    let C:=fun t => univ.filter (fun i => if i ∈ A then t<m i else k≤t+m i)
    have covers t (tm : t ∈ range k) x y (e : exchange A x y) : x ∈ C t ∨ y ∈ C t := by
      have hin:=e.1; have hout:=e.2.1; simp [C,hin,hout]; have :=edge x y e; omega
    have tally i : ((range k).filter (fun t => i ∈ C t)).card≤m i := by
      by_cases mem : i ∈ A
      · have sub : (range k).filter (fun t => i ∈ C t)⊆range (m i) := by
          intro t tm; simpa [C,mem] using (mem_filter.mp tm).2
        simpa using card_le_card sub
      · have sub : (range k).filter (fun t => i ∈ C t)⊆Ico (k-m i) k := by
          intro t tm; obtain ⟨lt,keep⟩:=mem_filter.mp tm; simp [C,mem] at keep; simp_all
        have :=card_le_card sub; rw [Nat.card_Ico] at this; omega
    have col i : (∑ t ∈ range k,if i ∈ C t then w i else 0)≤w i*m i := by
      rw [←sum_filter]; simp only [sum_const,nsmul_eq_mul]; rw [mul_comm]
      exact Nat.mul_le_mul_left _ (tally i)
    let f:=fun t => ∑ i ∈ C t,w i
    have rows t : f t=∑ i,if i ∈ C t then w i else 0 := by simp [f]
    have total : (∑ t ∈ range k,f t)≤B := by
      simp_rw [rows]; rw [sum_comm]; exact le_trans (sum_le_sum (fun i _ => col i)) cost
    obtain ⟨t,tm,cheap⟩:=exists_min_image (range k) f ⟨0,mem_range.mpr pos⟩
    have le:=sum_le_sum (s:=range k) (f:=fun _ => f t) (g:=f) cheap
    exact ⟨C t,covers t tm,le_trans (by simpa using le : k*f t≤∑ t ∈ range k,f t) total⟩
  · rintro ⟨C,hit,low⟩; let m:=fun i => if i ∈ C then k else 0
    refine ⟨m,(nearest A ok m k).2 ?_,?_⟩
    · intro x y e; rcases hit x y e with h|h <;> simp [m,h]
    · simpa [m,mul_ite,←sum_filter,←sum_mul,mul_comm k] using low

end IdealAudit
