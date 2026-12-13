/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.Matching.AssignmentDuality
import Mathlib.Tactic

/-! # Pricing tests whose output classes have no common public names -/

@[expose] public section
namespace StarPacket
open Finset

/-- **The local separation supply is total multiplicity minus the heaviest neighbor.**
At one named class, query its finitely many possible neighbors with the
indicated natural repetition counts. A permutation of answer names can match
only one of those neighbors, so at most the largest multiplicity is captured.
The empty multiset has supply zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives input probes. The
star-packet account is local. Defined here. -/
def supply {I : Type*} [Fintype I] (x : I → Nat) := (∑ i,x i)-univ.sup x

private theorem account {I : Type*} [Fintype I] (x : I → Nat) :
    supply x+univ.sup x=∑ i,x i := by
  apply Nat.sub_add_cancel; apply Finset.sup_le; intro i im
  exact single_le_sum (fun _ _ => Nat.zero_le _) im

private theorem dual {I : Type*} [Finite I] [Nonempty I] (m : I → I → Nat) :
    ∃ u v : I → Nat, ∃ σ : Equiv.Perm I, (∀ i j, m i j≤u i+v j) ∧ ∀ i,m i (σ i)=u i+v (σ i) := by
  classical
  let _ := Fintype.ofFinite I
  let M:=∑ i, ∑ j,m i j
  have cap i j : m i j≤M := (single_le_sum (f:=m i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f:=fun i => ∑ j,m i j) (fun _ _ => Nat.zero_le _) (mem_univ i))
  obtain ⟨a,b,σ,h,tight⟩:=Equiv.Perm.exists_int_assignment_dual (fun _ _ : I => True)
    (fun i j => (M:ℤ)-m i j) (fun i j _ => by have :=cap i j; omega) ⟨1,fun _ => trivial⟩
  obtain ⟨q,_,mx⟩:=exists_max_image univ b univ_nonempty
  let u:=fun i => ((M:ℤ)-a i-b q).toNat
  let v:=fun j => (b q-b j).toNat
  have hu i : 0≤(M:ℤ)-a i-b q := by have :=h i q trivial; omega
  have hv j : 0≤b q-b j := sub_nonneg.mpr (mx j (mem_univ j))
  refine ⟨u,v,σ,?_,?_⟩
  · intro i j; have :=h i j trivial; dsimp [u,v]; omega
  · intro i; have :=(tight i).2; have :=hu i; have :=hv (σ i); dsimp [u,v]; omega

/-- **Row and column packets give the exact budget for tests with unnamed answers.**
Two candidate secrets induce possibly different classes for each query, on
one finite nonempty alphabet. A query of an allowed class pair may be repeated
any natural number of times at its own nonnegative integer price. The required
number of disagreements is fixed. The two explanations may use any relative
permutation of the answer names; one permutation applies to the entire book.
An affordable separating book exists exactly when row-centered and column-
centered purchases give enough combined local supply at that budget. The two
banks are selected independently except for the total supply and price; no
permutation test remains in the purchase criterion. Forbidden cells are never
bought. For lie allowances a and b require a plus b plus one disagreements.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text gives coordinate probes.
The anonymous-answer purchase criterion is local. Proved here. -/
theorem price {I : Type*} [Fintype I] [Nonempty I] (allowed : I → I → Prop)
    (c : I → I → Nat) (d B : Nat) :
    let vol := fun m : I → I → Nat => ∑ i, ∑ j,m i j
    let bill := fun m : I → I → Nat => ∑ i, ∑ j,c i j*m i j
    let legal := fun m : I → I → Nat => ∀ i j, ¬allowed i j → m i j=0
    (∃ m, legal m ∧ bill m≤B ∧ ∀ π : Equiv.Perm I, d+(∑ i,m i (π i))≤vol m) ↔
      ∃ r s, legal r ∧ legal s ∧ bill r+bill s≤B ∧
        d≤(∑ i,supply (r i))+(∑ j,supply (fun i => s i j)) := by
  classical
  intro vol bill legal
  have mass (r s m : I → I → Nat) (h : ∀ i j,m i j=r i j+s i j) :
      bill m=bill r+bill s ∧ vol m=(∑ i, ∑ j,r i j)+(∑ j, ∑ i,s i j) := by
    constructor
    · dsimp [bill]; simp_rw [h,Nat.mul_add,sum_add_distrib]
    · dsimp [vol]; simp_rw [h,sum_add_distrib]
      rw [show (∑ i, ∑ j,s i j)=(∑ j, ∑ i,s i j) from sum_comm]
  have bank (x : I → I → Nat) :
      (∑ i,supply (x i))+(∑ i,univ.sup (x i))=∑ i, ∑ j,x i j := by
    rw [←sum_add_distrib]; exact sum_congr rfl (fun i _ => account (x i))
  constructor
  · rintro ⟨m,ok,cost,safe⟩; obtain ⟨u,v,π,bd,eq⟩:=dual m
    let r:=fun i j => min (m i j) (u i); let s:=fun i j => m i j-r i j
    have split i j : m i j=r i j+s i j := by dsimp [r,s]; omega
    obtain ⟨fees,size⟩:=mass r s m split
    refine ⟨r,s,fun i j no => by simp [r,ok i j no],fun i j no => by simp [s,ok i j no],
      fees ▸ cost,?_⟩
    have row : (∑ i,univ.sup (r i))≤∑ i,u i := by
      apply sum_le_sum; intro i _; apply Finset.sup_le; intro j _; exact min_le_right ..
    have col : (∑ j,univ.sup (fun i => s i j))≤∑ j,v j := by
      apply sum_le_sum; intro j _; apply Finset.sup_le; intro i _
      have h:=bd i j; dsimp [r,s]; omega
    have captured:=safe π; simp_rw [eq,sum_add_distrib] at captured
    rw [Equiv.sum_comp π v] at captured
    have a:=bank r; have b:=bank (fun j i => s i j); omega
  · rintro ⟨r,s,rl,sl,cost,enough⟩; let m:=fun i j => r i j+s i j
    obtain ⟨fees,size⟩:=mass r s m (fun _ _ => rfl)
    refine ⟨m,fun i j no => by simp [m,rl i j no,sl i j no],fees ▸ cost,?_⟩; intro π
    let R:=fun i => univ.sup (r i); let C:=fun j => univ.sup (fun i => s i j)
    have captured : (∑ i,m i (π i))≤(∑ i,R i)+(∑ j,C j) := by
      rw [←Equiv.sum_comp π C,←sum_add_distrib]; apply sum_le_sum; intro i _
      exact Nat.add_le_add (Finset.le_sup (s:=univ) (f:=r i) (mem_univ (π i)))
        (Finset.le_sup (s:=univ) (f:=fun j => s j (π i)) (mem_univ i))
    have a:=bank r; have b:=bank (fun j i => s i j); dsimp [R,C] at captured; omega

/-- **Independent star packets preserve the price and realize all local supply.**
Fix one answer class as center and a finite alphabet of neighbors. Each packet
uses distinct neighbors once; its price is their total nonnegative integer
cost, and it guarantees its size minus one disagreements. For any vector of
repetitions, the nonempty levels below its largest entry give packets with
exactly its price and supply. Conversely any finite list of nonempty packets
can be pooled as one repetition vector with the same price and at least their
total guarantee. Thus one may optimize a menu of actual packets independently
at every row or column center, not just choose an abstract dual potential.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text motivates repeated queries.
The lossless packet reduction is local. Proved here. -/
theorem packets {I : Type*} [Fintype I] [DecidableEq I] (cost : I → Nat) :
    let pile := fun (k : Nat) (S : Nat → Finset I) i => ((range k).filter (fun j => i ∈ S j)).card
    (∀ x : I → Nat, ∃ k S,(∀ j<k, (S j : Finset I).Nonempty) ∧ pile k S=x ∧
      (∑ i,cost i*x i)=(∑ j ∈ range k, ∑ i ∈ S j,cost i) ∧
      supply x=(∑ j ∈ range k,((S j).card-1))) ∧
    ∀ k S,(∀ j<k, (S j : Finset I).Nonempty) →
      (∑ i,cost i*pile k S i)=(∑ j ∈ range k, ∑ i ∈ S j,cost i) ∧
      (∑ j ∈ range k,((S j).card-1))≤supply (pile k S) := by
  classical
  intro pile
  have totals (k : Nat) (S : Nat → Finset I) (c : I → Nat) :
      (∑ i,c i*pile k S i)=∑ j ∈ range k, ∑ i ∈ S j,c i := by
    dsimp [pile]; simp_rw [card_filter,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    calc (∑ i, c i*(if i ∈ S j then 1 else 0)) = ∑ i, if i ∈ S j then c i else 0 := by
           apply sum_congr rfl; intro i _; split_ifs <;> simp
         _ = ∑ i ∈ S j,c i := by simp
  have volumes k (S : Nat → Finset I) (all : ∀ j<k,(S j).Nonempty) :
      (∑ j ∈ range k,((S j).card-1))+k=∑ i,pile k S i := by
    have size:=totals k S (fun _ => 1); simp only [one_mul,sum_const_nat,mul_one] at size
    rw [size]; calc _ = ∑ j ∈ range k,(((S j).card-1)+1) := by simp [sum_add_distrib]
                    _ = _ := by
                      apply sum_congr rfl; intro j jm
                      have h:=card_pos.mpr (all j (mem_range.mp jm)); omega
  constructor
  · intro x; let k:=univ.sup x; let S:=fun j => univ.filter (fun i => j<x i)
    have all j (l : j<k) : (S j).Nonempty := by
      by_contra! no; have ub : k≤j := by
        apply Finset.sup_le; intro i _; by_contra! bad
        have m : i ∈ S j := mem_filter.mpr ⟨mem_univ _,bad⟩
        rw [no] at m; exact notMem_empty _ m
      omega
    have eq : pile k S=x := by
      funext i; have h:=Finset.le_sup (s:=univ) (f:=x) (mem_univ i)
      have e : (range k).filter (fun j => i ∈ S j)=range (x i) := by ext j; simp [S]; omega
      change ((range k).filter _).card=_; rw [e,card_range]
    refine ⟨k,S,all,eq,eq ▸ totals k S cost,?_⟩; have v:=volumes k S all; rw [eq] at v
    exact Nat.add_right_cancel (show supply x+k=(∑ j ∈ range k,((S j).card-1))+k from
      (account x).trans v.symm)
  · intro k S all; refine ⟨totals k S cost,?_⟩; have v:=volumes k S all; have a:=account (pile k S)
    have l : univ.sup (pile k S)≤k := by
      apply Finset.sup_le; intro i _; simpa [pile] using card_filter_le (range k) (fun j => i ∈ S j)
    omega

end StarPacket
