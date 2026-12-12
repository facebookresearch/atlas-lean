/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Ordering probes on a correlated finite table of seed successes -/

@[expose] public section
namespace SeedOrder
open Finset

/-- **A failed probe leaves exactly the unresolved inputs on which its fixed run fails.**
Successes at different probes may be arbitrarily correlated across input rows.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, randomized computation, pp. 115–116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes computations whose
transitions are chosen by fair coin flips. Defined here. -/
def miss {I P : Type*} (ok : P → I → Bool) (U : Finset I) (a : P) := U.filter (fun i => !ok a i)

/-- **The bill charges each probe once for every unresolved unit of input weight.**
Each input leaves the pool after its first success. If the entire bank fails, that input
pays for every probe; there is no additional terminal charge.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, randomized computation, pp. 115–116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives acceptance at
specified random choices. Defined here. -/
def bill {I P : Type*} (ok : P → I → Bool) (w : I → Nat) : Finset I → List P → Nat
  | _,[] => 0 | U,a::s => (∑ i ∈ U,w i)+bill ok w (miss ok U a) s

/-- **The subset optimum chooses one remaining probe and solves for the rows that survive it.**
Use fuel equal to the number of probes for a full permutation. Probe identities are
used once even when their success columns agree.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, randomized computation, pp. 115–116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the fixed-randomness
computations. Defined here. -/
def best {I P : Type*} [DecidableEq P] (ok : P → I → Bool) (w : I → Nat) :
    Nat → Finset I → Finset P → Nat
  | 0,_,_ => 0
  | n+1,U,S => if h : S.Nonempty then
      (∑ i ∈ U,w i)+S.inf' h (fun a => best ok w n (miss ok U a) (S.erase a)) else 0

/-- **The subset recurrence gives the attained optimum and a conditional adjacent-swap test.**
The order is fixed for the whole input batch. After an arbitrary prefix, of two consecutive
probes it is no more costly to try the one leaving less surviving weight first. The rows
after both probes are the same either way. This comparison depends on the prefix; no
independent-success law or fixed global sorting ratio is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, randomized computation, pp. 115–116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives probabilistic
computation via random choices. Proved here. -/
theorem schedule {I P : Type*} [DecidableEq P] (ok : P → I → Bool) (w : I → Nat)
    (U : Finset I) (S : Finset P) :
    IsLeast {c | ∃ s : List P,s.Nodup ∧ s.toFinset=S ∧ bill ok w U s=c}
      (best ok w S.card U S) ∧
    ∀ pre a b post,let V := pre.foldl (miss ok) U
      bill ok w U (pre++a::b::post)≤bill ok w U (pre++b::a::post) ↔
        (∑ i ∈ miss ok V a,w i)≤∑ i ∈ miss ok V b,w i := by
  classical
  have opt (R : Finset P) (V : Finset I) : IsLeast {c | ∃ s : List P,s.Nodup ∧ s.toFinset=R ∧
      bill ok w V s=c} (best ok w R.card V R) := by
    induction R using Finset.strongInductionOn generalizing V with
    | _ R ih =>
      by_cases empty : R=∅
      · subst R; refine ⟨⟨[],by simp,by simp,rfl⟩,?_⟩; simp [best]
      · have non := nonempty_iff_ne_empty.mpr empty; let m := R.card-1
        have len : R.card=m+1 := by have := card_pos.mpr non; dsimp [m]; omega
        let price (a : P) := best ok w m (miss ok V a) (R.erase a)
        have recur : best ok w R.card V R=(∑ i ∈ V,w i)+R.inf' non price := by
          rw [len,best, dite_eq_left non]
        have smaller (a) (am : a ∈ R) : IsLeast {c | ∃ s : List P,s.Nodup ∧ s.toFinset=R.erase a ∧
            bill ok w (miss ok V a) s=c} (price a) := by
          simpa only [price,m,card_erase_of_mem am] using ih _ (erase_ssubset am) (miss ok V a)
        obtain ⟨a,ar,cheap⟩ := exists_mem_eq_inf' non price
        obtain ⟨tail,nd,set,sz⟩ := (smaller a ar).1
        refine ⟨⟨a::tail,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩,?_⟩
        · intro atail; have am := List.mem_toFinset.mpr atail; rw [set] at am
          exact notMem_erase _ _ am
        · simp [set,ar]
        · rw [bill,sz,recur,cheap]
        · rintro _ ⟨s,nd,eq,rfl⟩; cases s with
          | nil => simp_all
          | cons b rest => obtain ⟨notIn,tailOK⟩ := List.nodup_cons.mp nd
                           have br : b ∈ R := eq ▸ (by simp)
                           have setR : rest.toFinset=R.erase b := by rw [←eq]; simp [notIn]
                           have low := (smaller b br).2 ⟨rest,tailOK,setR,rfl⟩
                           rw [recur,bill]; exact Nat.add_le_add_left ((inf'_le _ br).trans low) _
  have append (s t : List P) (V : Finset I) : bill ok w V (s++t)=
      bill ok w V s+bill ok w (s.foldl (miss ok) V) t := by
    induction s generalizing V with
    | nil => simp [bill]
    | cons a s ih => simp [bill,ih,add_assoc]
  refine ⟨opt S U,?_⟩; intro pre a b post V
  have same : miss ok (miss ok V a) b=miss ok (miss ok V b) a := by ext; simp [miss]; tauto
  rw [append,append]; simp only [bill]
  dsimp only [V] at same ⊢; rw [same]; omega

end SeedOrder
