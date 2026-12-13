/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Local visibility of a second template in nearest-distance queries -/

@[expose] public section
namespace NearPair
open Finset

/-- **The reduction in distance below the nearer reference is the observable advantage.**
Start from a blank probe and flip the coordinates in the query. Relative to the
nearer template the other one adds sites $G$, drops sites $L$, and has weight
gap $d$. The two sets are disjoint. Common sites do not change the advantage.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary input queries.
The local distance statistic is local. Defined here. -/
def gain {I : Type*} [DecidableEq I] (d : Nat) (G L Q : Finset I) : ℤ :=
  max 0 (2*((Q ∩ G).card:ℤ)-2*((Q ∩ L).card:ℤ)-d)

/-- **The raw minimum-distance oracle supplies the reference and then the advantage.**
Assume the two template weights differ by at least two. Blank and singleton
probes identify the lighter template even when the heavier one ties on a
singleton. At every probe, subtracting the reported minimum from the now-known
reference distance gives exactly the advantage of the added and removed sites.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite queries. The
conversion to the local oracle is local. Proved here. -/
theorem oracle {I : Type*} [DecidableEq I] (A B : Finset I) (d : Nat) (sep : 2 ≤ d)
    (weights : A.card + d = B.card) :
    let dist := fun (P Q : Finset I) => (P.card:ℤ)+Q.card-2*((Q ∩ P).card:ℤ)
    let read := fun Q => min (dist A Q) (dist B Q)
    read ∅=A.card ∧ (∀ i,i ∈ A ↔ read {i}<read ∅) ∧
      ∀ Q,dist A Q-read Q=gain d (B \ A) (A \ B) Q := by
  intro dist read
  have raw Q : dist A Q-dist B Q=2*((Q ∩ (B \ A)).card:ℤ)-2*((Q ∩ (A \ B)).card:ℤ)-d := by
    have x:=card_inter_add_card_sdiff (Q ∩ A) B; have y:=card_inter_add_card_sdiff (Q ∩ B) A
    rw [inter_sdiff_assoc] at x y; rw [inter_right_comm] at x
    dsimp only [dist]; omega
  have empty : read ∅=A.card := by dsimp [read,dist]; simp; omega
  refine ⟨empty,?_,?_⟩
  · intro i; rw [empty]; dsimp [dist,read]; by_cases a : i ∈ A <;> by_cases b : i ∈ B <;>
      simp [a,b] <;> omega
  · intro Q; change dist A Q-min (dist A Q) (dist B Q)=_
    dsimp only [gain]; rw [←raw]; omega

/-- **The farther template appears in two distinct stages of the local query ball.**
Assume its weight exceeds the nearer one's by at least two. The nearer template
then supplies every singleton distance. With $k$ one more than half the rounded-down
gap, no smaller query can reveal the farther one. Positive advantages at the first
active radius are precisely all its $k$-subsets of added sites; their common height
identifies the weight gap. Removed sites are invisible there except for their
number. Adjoining any candidate old site to one active query detects exactly
whether it was removed, so the next radius suffices for complete identification.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies decision queries. The
activation and calibration theorem is local. Proved here. -/
theorem activation {I : Type*} [DecidableEq I] (G L : Finset I) (dis : Disjoint G L)
    (d : Nat) (gap : G.card = d + L.card) (sep : 2 ≤ d) :
    let k := d/2+1
    (∀ r,(∃ Q : Finset I,Q.card≤r ∧ 0<gain d G L Q) ↔ k≤r) ∧
      (∀ Q : Finset I,Q.card≤k → (0<gain d G L Q ↔ Q.card=k ∧ Q⊆G)) ∧
      (∀ Q : Finset I,Q.card=k → Q⊆G → gain d G L Q=2*(k:ℤ)-d ∧
        ∀ i,i ∉ G → (gain d G L (insert i Q)=0 ↔ i ∈ L)) ∧
      (∀ i,i ∈ G ↔ ∃ Q : Finset I,i ∈ Q ∧ Q.card≤k ∧ 0<gain d G L Q) ∧
        ∀ L' : Finset I,Disjoint G L' → L'.card=L.card → ∀ Q : Finset I,Q.card≤k →
          gain d G L' Q=gain d G L Q := by
  intro k
  have kpos : 0<k := Nat.succ_pos _; have space : k≤G.card := by dsimp [k]; omega
  have compute {Q : Finset I} (sub : Q⊆G) {K : Finset I} (dk : Disjoint G K) :
      gain d G K Q=max 0 (2*(Q.card:ℤ)-d) := by
    simp [gain,inter_eq_left.mpr sub,Finset.disjoint_iff_inter_eq_empty.mp (dk.mono_left sub)]
  have shape {K : Finset I} (dk : Disjoint G K) Q (small : Q.card≤k) :
      0<gain d G K Q ↔ Q.card=k ∧ Q⊆G := by
    constructor
    · intro ok; have cut:=card_le_card (inter_subset_left (s₁:=Q) (s₂:=G))
      dsimp [gain,k] at ok small ⊢; have eql : (Q ∩ G).card=Q.card := by omega
      have eq := eq_of_subset_of_card_le (inter_subset_left (s₁:=Q) (s₂:=G)) eql.ge
      exact ⟨by omega,inter_eq_left.mp eq⟩
    · rintro ⟨eq,sub⟩; rw [compute sub dk,eq]; dsimp [k]; omega
  refine ⟨?_,fun Q sm => shape dis Q sm,?_,?_,?_⟩
  · intro r; constructor
    · rintro ⟨Q,qr,pos⟩; by_contra! no; have eq:=((shape dis Q (by omega)).1 pos).1; omega
    · intro h; obtain ⟨Q,sub,sz⟩:=exists_subset_card_eq space
      exact ⟨Q,sz ▸ h,(shape dis Q sz.le).2 ⟨sz,sub⟩⟩
  · intro Q sz sub; have lo : (0:ℤ)<2*(k:ℤ)-d := by dsimp [k]; omega
    refine ⟨by rw [compute sub dis,sz,max_eq_right lo.le],?_⟩; intro i out
    have newG : insert i Q ∩ G=Q := by ext j; simp only [mem_inter,mem_insert]; grind
    have old : Q ∩ L=∅ := Finset.disjoint_iff_inter_eq_empty.mp (dis.mono_left sub)
    by_cases mem : i ∈ L
    · have newL : insert i Q ∩ L={i} := by
        ext j; simp only [mem_inter,mem_insert,mem_singleton]
        have dd:=Finset.disjoint_left.mp (dis.mono_left sub); grind
      simp [gain,newG,newL,sz,mem]; dsimp [k]; omega
    · have newL : insert i Q ∩ L=∅ := by rw [insert_inter_of_notMem mem,old]
      simp [gain,newG,newL,sz,mem]; omega
  · intro i; constructor
    · intro hit; obtain ⟨Q,sub,sz⟩:=exists_subset_card_eq (s:=G.erase i) (n:=k-1) (by
        rw [card_erase_of_mem hit]; omega)
      have absent : i ∉ Q := fun m => (mem_erase.mp (sub m)).1 rfl
      have eq : (insert i Q).card=k := by rw [card_insert_of_notMem absent,sz]; omega
      have ss : insert i Q⊆G := insert_subset hit (sub.trans (erase_subset ..))
      exact ⟨insert i Q,mem_insert_self ..,eq.le,(shape dis _ eq.le).2 ⟨eq,ss⟩⟩
    · rintro ⟨Q,m,sm,hit⟩; exact ((shape dis Q sm).1 hit).2 m
  · intro K dk _ Q sm; by_cases good : Q.card=k ∧ Q⊆G
    · rw [compute good.2 dis,compute good.2 dk]
    · have h := mt (shape dis Q sm).1 good; have g := mt (shape dk Q sm).1 good
      have a : 0≤gain d G L Q := le_max_left ..; have b : 0≤gain d G K Q := le_max_left ..; omega

end NearPair
