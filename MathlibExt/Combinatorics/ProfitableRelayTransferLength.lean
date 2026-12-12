/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Shortest profitable directory relay

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes a static address table. The toll-adjusted
coalition criterion for moving directory entries is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ProfitableRelayTransferLength
open Finset

/-- **Change of squared bucket loads, less tolls, from simultaneous relay intervals.**
Represent each forward relay by its first and last buckets $(a,b)$. It moves one key
on each link from $a$ through $b-1$. Intermediate arrivals cancel intermediate
departures. In disjoint relays a bucket is the start or the end of at most one chain.
The signed endpoint correction below is applied before squaring; link costs are added
along each whole relay. Positive gain means a net improvement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes static hash-table addresses. The
squared-load and link-toll accounting for simultaneous relays is defined here. -/
def gain (n : ℕ) (load toll : ℕ → ℤ) (C : Finset (ℕ × ℕ)) :=
  let shift := fun i ↦ ∑ p∈C,((if p.2=i then 1 else 0)-(if p.1=i then 1 else 0) : ℤ)
  (∑ i∈range n,((load i)^2-(load i+shift i)^2))-∑ p∈C,∑ j∈Ico p.1 p.2,toll j

/-- **Profitable cooperation at a move budget has a single relay witness.** An
admissible interval stays inside the directory, every participating bucket has a key
available to advance, and different closed intervals in a plan are disjoint. Charge
one move per link. A profitable plan of at most $k$ moves exists exactly when one
interval of that length budget has twice its endpoint load drop greater than its toll
sum plus two. In particular the certificate may cross links individually unprofitable.
Integer loads and tolls are used; even signed tolls satisfy the criterion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses storage at hash addresses. The budgeted
coalition criterion in this relay model is derived here. -/
theorem witness (n k : ℕ) (load toll : ℕ → ℤ) (openLink : ℕ → Prop) :
    let ok := fun p : ℕ × ℕ ↦ p.1<p.2 ∧ p.2<n ∧ ∀ j∈Ico p.1 p.2,openLink j ∧ 0<load j
    let dis := fun (p q : ℕ × ℕ) ↦ p.2<q.1 ∨ q.2<p.1
    (∃ C : Finset (ℕ × ℕ),(∀ p∈C,ok p) ∧ (C : Set (ℕ × ℕ)).Pairwise dis ∧
      (C.sum (fun p : ℕ × ℕ ↦ p.2-p.1))≤k ∧ 0<gain n load toll C) ↔
      ∃ p : ℕ × ℕ,ok p ∧ p.2-p.1≤k ∧ 2+(∑ j∈Ico p.1 p.2,toll j)<2*(load p.1-load p.2) := by
  classical
  intro ok dis
  let val := fun p : ℕ × ℕ ↦ 2*(load p.1-load p.2)-2-(∑ j∈Ico p.1 p.2,toll j)
  have total (C : Finset (ℕ × ℕ)) (good : ∀ p∈C,ok p) (sep : (C : Set _).Pairwise dis) :
      gain n load toll C=∑ p∈C,val p := by
    let step := fun (i : ℕ) (p : ℕ × ℕ) ↦ ((if p.2=i then 1 else 0)-(if p.1=i then 1 else 0) : ℤ)
    let localCost := fun i p ↦ (load i)^2-(load i+step i p)^2
    have each i : (load i)^2-(load i+(∑ p∈C,step i p))^2=∑ p∈C,localCost i p := by
      by_cases ex : ∃ p∈C,step i p≠0
      · obtain ⟨p,hp,active⟩ := ex
        have unique q (hq : q∈C) (ne : q≠p) : step i q=0 := by
          obtain ⟨pa,_,_⟩ := good p hp; obtain ⟨qa,_,_⟩ := good q hq; have h := sep hq hp ne
          dsimp only [dis] at h; dsimp only [step] at active ⊢; split_ifs at * <;> omega
        rw [sum_eq_single_of_mem p hp unique,
          sum_eq_single_of_mem p hp (fun q hq ne ↦ by simp [localCost,unique q hq ne])]
      · push Not at ex
        rw [sum_eq_zero (fun p hp ↦ ex p hp),
          sum_eq_zero (fun p hp ↦ by simp [localCost,ex p hp])]; ring
    have run p (hp : p∈C) : (∑ i∈range n,localCost i p)=2*(load p.1-load p.2)-2 := by
      obtain ⟨ab,bn,_⟩ := good p hp
      have point i : localCost i p=(if i=p.1 then 2*load p.1-1 else 0)+
          (if i=p.2 then -(2*load p.2)-1 else 0) := by
        dsimp only [localCost,step]; by_cases u : i=p.1 <;> by_cases v : i=p.2 <;> grind
      simp_rw [point,sum_add_distrib]; simp [show p.1<n by omega,bn]; ring
    dsimp only [gain]; change (∑ i∈range n,((load i)^2-(load i+∑ p∈C,step i p)^2))-_=_
    simp_rw [each]; rw [sum_comm]
    rw [← sum_sub_distrib]; exact sum_congr rfl (fun p hp ↦ by rw [run p hp])
  constructor
  · rintro ⟨C,good,sep,cap,positive⟩; rw [total C good sep] at positive
    obtain ⟨p,hp,h⟩ := exists_lt_of_sum_lt (f := fun _ ↦ (0:ℤ)) (g := val) (by simpa using positive)
    have budget :=
      (single_le_sum (f := fun q : ℕ × ℕ ↦ q.2-q.1) (fun _ _ ↦ Nat.zero_le _) hp).trans cap
    exact ⟨p,good p hp,budget,by dsimp [val] at h; omega⟩
  · rintro ⟨p,good,cap,h⟩; have fit : ∀ q∈({p} : Finset _),ok q := by simpa using good
    have sep : (({p} : Finset _) : Set _).Pairwise dis := by simp
    exact ⟨{p},fit,sep,by simpa using cap,by rw [total _ fit sep,sum_singleton]; dsimp [val]; omega⟩

end MathlibExt.Combinatorics.ProfitableRelayTransferLength
