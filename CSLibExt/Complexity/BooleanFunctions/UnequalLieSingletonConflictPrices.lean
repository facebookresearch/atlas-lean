/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Pricing singleton probes for unequal lie budgets -/

@[expose] public section
namespace NameCover
open Finset

/-- **The neighbor set consists of names conflicting with at least one name in a chosen set.**
The conflict relation is supplied on a finite set of secrets. Each permitted
query tests equality with just one name.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies input-bit
probes. The conflict model is local. Defined here. -/
noncomputable def near {I : Type*} [Fintype I] (R : I → I → Prop) (S : Finset I) : Finset I :=
  open Classical in univ.filter (fun j => ∃ i ∈ S,R i j)

private theorem member {I : Type*} [Fintype I] (R : I → I → Prop) (S : Finset I) j :
    j ∈ near R S ↔ ∃ i ∈ S,R i j := by classical simp [near]

/-- **Separate lie allowances permit independent savings at each deficit level.**
The names form a finite set with a symmetric, irreflexive conflict relation.
The natural number K bounds every allowance. A fixed schedule tests each name
a predetermined number of times and must distinguish distinct conflicting names despite
their possibly unequal nonnegative integer lie allowances. Every singleton probe has its
own nonnegative integer price. Start with one purchase above each allowance.
Choose a conflict-free set of names to reach their allowances, saving one unit
price each. At each further level choose any subset of these names whose
allowances exceed the level. Save that subset's price minus the price of its
neighbors. The maximum saving at every level can be attained simultaneously:
the maximizing subsets need not be supplied as a nested family. The stated
budget test is exact even with no conflicts, zero prices, or zero allowances.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary queries. The
heterogeneous audit price formula is local. Proved here. -/
theorem price {I : Type*} [Fintype I] (R : I → I → Prop)
    (sym : ∀ i j, R i j → R j i) (irr : ∀ i, ¬R i i) (b w : I → Nat) (K : Nat)
    (cap : ∀ i, b i ≤ K) (B : ℤ) :
    let mass := fun S : Finset I => ∑ i ∈ S,(w i : ℤ)
    let gain := fun S : Finset I => mass S-mass (near R S)
    let base := ∑ i,(w i : ℤ)*(b i+1)
    let safe := fun m : I → Nat => ∀ i j, i ≠ j → R i j → b i+b j+1 ≤ m i+m j
    (∃ m, safe m ∧ (∑ i,(w i : ℤ)*m i) ≤ B) ↔
      ∃ S : Finset I, (∀ i ∈ S, ∀ j ∈ S, ¬R i j) ∧ ∃ A : Fin K → Finset I,
        (∀ t, A t ⊆ S.filter (fun i => t.val < b i)) ∧
        (∀ t C, C ⊆ S.filter (fun i => t.val < b i) → gain C ≤ gain (A t)) ∧
        base-mass S-(∑ t,gain (A t)) ≤ B := by
  classical
  intro mass gain base safe
  let cnt:=fun (A : Fin K → Finset I) i => (univ.filter (fun t => i ∈ A t)).card
  let pay:=fun (A : Fin K → Finset I) i => cnt (fun t => near R (A t)) i
  have pref (k : Nat) (hk : k≤K) : (univ.filter (fun t : Fin K => t.val<k)).card=k := by
    let F:=(univ : Finset (Fin K)).filter (fun t => t.val<k)
    have eq : F.image Fin.val=range k := by
      ext j; simp only [mem_image,mem_range,F,mem_filter,mem_univ,true_and]; constructor
      · rintro ⟨a,h,rfl⟩; exact h
      · intro h; exact ⟨⟨j,by omega⟩,h,rfl⟩
    calc F.card = (F.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
         _ = k := by rw [eq,card_range]
  have levels (A : Fin K → Finset I) : (∑ t,mass (A t))=∑ i,(w i:ℤ)*(cnt A i) := by
    have each t : mass (A t)=∑ i,if i ∈ A t then (w i:ℤ) else 0 := by simp [mass]
    simp_rw [each]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [←sum_filter]; simp [cnt,mul_comm]
  have inventory (S : Finset I) (ind : ∀ i ∈ S,∀ j ∈ S,¬R i j) (A : Fin K → Finset I)
      (legal : ∀ t,A t⊆S.filter (fun i => t.val<b i)) :
      ∃ m : I → Nat,safe m ∧ (∑ i,(w i:ℤ)*m i)=base-mass S-(∑ t,gain (A t)) ∧
        ∀ i,m i=(if i ∈ S then b i-cnt A i else b i+1+pay A i) := by
    let m:=fun i => if i ∈ S then b i-cnt A i else b i+1+pay A i
    have low i : cnt A i≤b i := by
      rw [←pref _ (cap i)]; apply card_le_card; intro t tm
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (legal t (mem_filter.mp tm).2)).2⟩
    have transfer i j (edge : R i j) : cnt A i≤pay A j := by
      apply card_le_card; intro t tm; exact mem_filter.mpr ⟨mem_univ _,(member ..).2
        ⟨i,(mem_filter.mp tm).2,edge⟩⟩
    have no i (im : i ∉ S) : cnt A i=0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro t tm; exact im (mem_filter.mp (legal t (mem_filter.mp tm).2)).1
    have none i (im : i ∈ S) : pay A i=0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro t tm
      obtain ⟨j,jm,e⟩:=(member ..).1 (mem_filter.mp tm).2
      exact ind j (mem_filter.mp (legal t jm)).1 i im e
    refine ⟨m,?_,?_,fun _ => rfl⟩
    · intro i j _ edge; have left:=transfer i j edge; have right:=transfer j i (sym i j edge)
      have ni:=low i; have nj:=low j; dsimp [m]; split_ifs <;> first | omega | grind
    · change _=base-mass S-∑ t,(mass (A t)-mass (near R (A t)))
      rw [sum_sub_distrib,levels A,levels (fun t => near R (A t))]
      have total : mass S=∑ i,if i ∈ S then (w i:ℤ) else 0 := by simp [mass]
      rw [total]; dsimp only [base]; rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro i _; dsimp only [m]; by_cases im : i ∈ S
      · simp only [im,ite_true,Nat.cast_sub (low i),
          ←show pay A i=cnt (fun t => near R (A t)) i from rfl,
          none i im,Nat.cast_zero,mul_zero,sub_zero]; ring
      · simp [im,no i im,pay]; ring
  constructor
  · rintro ⟨m,ok,expense⟩
    let S:=univ.filter (fun i => m i≤b i)
    have ind i (im : i ∈ S) j (jm : j ∈ S) (e : R i j) : False := by
      have h:=ok i j (fun eq => irr j (eq ▸ e)) e
      have u:=(mem_filter.mp im).2; have v:=(mem_filter.mp jm).2; omega
    let D:=fun (t : Fin K) => S.filter (fun i => t.val<b i-m i)
    have legal t : D t⊆S.filter (fun i => t.val<b i) := by
      intro i im; obtain ⟨s,l⟩:=mem_filter.mp im; exact mem_filter.mpr ⟨s,by omega⟩
    obtain ⟨m₀,_,balance,form⟩:=inventory S ind D legal
    have cheaper i : m₀ i≤m i := by
      rw [form]; split_ifs with im
      · have c : cnt D i=b i-m i := by
          have eq : univ.filter (fun t : Fin K => i ∈ D t)=
              univ.filter (fun t => t.val<b i-m i) := by
            ext t; simp [D,im]
          dsimp only [cnt]; rw [eq]; exact pref _ ((Nat.sub_le ..).trans (cap i))
        rw [c]; omega
      · have le : b i+1≤m i := by simpa [S] using im
        have p : pay D i≤m i-(b i+1) := by
          let k:=min K (m i-(b i+1)); apply le_trans _ (min_le_right K _)
          calc pay D i ≤ (univ.filter (fun t : Fin K => t.val<k)).card := by
                  apply card_le_card; intro t tm
                  obtain ⟨j,jm,e⟩:=(member ..).1 (mem_filter.mp tm).2
                  have n:=(mem_filter.mp jm).2
                  have h:=ok j i (fun eq => irr i (eq ▸ e)) e; have :=t.isLt
                  apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; dsimp [k]; omega
               _ = k := pref k (min_le_left ..)
        omega
    have original : base-mass S-(∑ t,gain (D t))≤B := by
      rw [←balance]; exact le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast cheaper i) (by positivity))) expense
    have chooseBest t : ∃ C ∈ (S.filter (fun i => (t:Fin K).val<b i)).powerset,
        ∀ U ∈ (S.filter (fun i => t.val<b i)).powerset,gain U≤gain C :=
      exists_max_image _ gain ⟨∅,empty_mem_powerset _⟩
    choose A eligible top using chooseBest
    refine ⟨S,ind,A,fun t => mem_powerset.mp (eligible t),
      fun t _ sub => top t _ (mem_powerset.mpr sub),?_⟩
    have :=sum_le_sum (s:=univ) (fun t _ => top t _ (mem_powerset.mpr (legal t))); omega
  · rintro ⟨S,ind,A,ok,_,limit⟩; obtain ⟨m,works,eq,_⟩:=inventory S ind A ok
    exact ⟨m,works,eq ▸ limit⟩

end NameCover
