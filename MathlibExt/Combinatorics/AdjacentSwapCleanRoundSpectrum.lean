/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Whole-directory reliability from local swap totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan considers retrieving data at named addresses. Here lookup errors come from
parallel exchanges of adjacent directory entries.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AdjacentSwapCleanRoundSpectrum
open Finset

/-- **Feasible link activity over a finite bank of directory scans.**
On the path with $n$ links, set $A_i$ lists the rounds in which link $i$
swaps its endpoints. Two neighboring links must never act in the same round.
The number of rounds in which some address moves is the size of their union;
subtracting it from the round budget gives the clean-round count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan asks for reliable lookups at stored addresses. The error mechanism here
applies disjoint adjacent exchanges during individual rounds. -/
def feasible (n M : ℕ) (w : ℕ → ℕ) (A : ℕ → Finset ℕ) : Prop :=
  (∀ i<n,A i⊆range M ∧ (A i).card=w i) ∧ ∀ i,i+1<n → Disjoint (A i) (A (i+1))

/-- **Every intermediate number of affected rounds occurs under the same link totals.**
Given any finite number of links and rounds and nonnegative integer swap
counts at the links, a specified number $u$ of affected rounds is possible
exactly when it is at most the round budget and total demand, at least each
link total, and at least the sum of each neighboring pair of totals. There
are no other integrality gaps. Zero links, zero demands and zero rounds are
included; link data beyond the last stated link are unused.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates directory lookup and its failure events. This question concerns
which global failure counts are compatible with the observed local counts. -/
theorem spectrum (n M u : ℕ) (w : ℕ → ℕ) :
    (∃ A,feasible n M w A ∧ ((range n).biUnion A).card=u) ↔
      u≤M ∧ u≤∑ i∈range n,w i ∧ (∀ i<n,w i≤u) ∧ ∀ i,i+1<n → w i+w (i+1)≤u := by
  classical
  constructor
  · rintro ⟨A,⟨h,dis⟩,rfl⟩; let U := (range n).biUnion A
    have sub i (hi : i<n) : A i⊆U := subset_biUnion_of_mem A (mem_range.mpr hi)
    refine ⟨?_,?_,?_,?_⟩
    · have inc : U ⊆ range M := by
        intro x hx; obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
        exact (h _ (mem_range.mp hi)).1 mem
      exact (card_le_card inc).trans_eq (card_range M)
    · exact card_biUnion_le.trans_eq (sum_congr rfl fun i hi ↦ (h i (mem_range.mp hi)).2)
    · intro i hi; rw [←(h i hi).2]; exact card_le_card (sub i hi)
    · intro i hi; rw [←(h i (by omega)).2,←(h (i+1) hi).2,←card_union_of_disjoint (dis i hi)]
      exact card_le_card (union_subset (sub i (by omega)) (sub (i+1) hi))
  · rintro ⟨budget,total,localCap,pairCap⟩
    let P := fun k ↦ ∑ i∈range k,w i
    let A := fun i ↦ (range (w i)).image fun j ↦ (P i+j)%u
    have step i : P (i+1)=P i+w i := sum_range_succ _ i
    have modInj (a j k : ℕ) (hj : j<u) (hk : k<u) (eq : (a+j)%u=(a+k)%u) : j=k :=
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) eq).eq_of_lt_of_lt hj hk
    have union (k : ℕ) : (range k).biUnion A=(range (P k)).image (·%u) := by
      induction k with
      | zero => simp [P]
      | succ k ih =>
        rw [range_add_one,biUnion_insert,ih,step]; ext x
        simp only [A,mem_union,mem_image,mem_range]
        constructor
        · rintro (⟨j,h,rfl⟩|⟨j,h,rfl⟩)
          · exact ⟨P k+j,by omega,rfl⟩
          · exact ⟨j,by omega,rfl⟩
        · rintro ⟨j,h,rfl⟩; by_cases small : j<P k
          · exact Or.inr ⟨j,small,rfl⟩
          · exact Or.inl ⟨j-P k,by omega,by rw [show P k+(j-P k)=j by omega]⟩
    refine ⟨A,⟨?_,?_⟩,?_⟩
    · intro i hi; have cap := localCap i hi; constructor
      · intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; have l := mem_range.mp hj
        exact mem_range.mpr ((Nat.mod_lt _ (by omega)).trans_le budget)
      · rw [show A i=(range (w i)).image (fun j ↦ (P i+j)%u) by rfl,card_image_of_injOn,card_range]
        intro j hj k hk eq
        exact modInj _ _ _ ((mem_range.mp hj).trans_le cap) ((mem_range.mp hk).trans_le cap) eq
    · intro i hi; apply disjoint_left.mpr; intro x a b
      obtain ⟨j,hj,rfl⟩ := mem_image.mp a; obtain ⟨k,hk,eq⟩ := mem_image.mp b
      have l := mem_range.mp hj; have r := mem_range.mp hk; have cap := pairCap i hi
      rw [step,add_assoc] at eq; have bad := modInj (P i) (w i+k) j (by omega) (by omega) eq; omega
    · rw [union]; have eq : (range (P n)).image (·%u)=range u := by
        ext i; simp only [mem_range,mem_image]; constructor
        · rintro ⟨j,h,rfl⟩; by_cases z : u=0
          · have zero k (hk : k∈range n) : w k=0 :=
              Nat.eq_zero_of_le_zero (z ▸ localCap k (mem_range.mp hk))
            have none := sum_eq_zero zero
            change j<∑ k∈range n,w k at h; omega
          · exact Nat.mod_lt _ (Nat.pos_of_ne_zero z)
        · intro i0; exact ⟨i,i0.trans_le total,Nat.mod_eq_of_lt i0⟩
      rw [eq,card_range]

end MathlibExt.Combinatorics.AdjacentSwapCleanRoundSpectrum
