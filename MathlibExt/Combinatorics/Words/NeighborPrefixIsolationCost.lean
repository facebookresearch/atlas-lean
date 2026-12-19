/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # First identifying prefixes for a sorted dictionary of binary keys -/

@[expose] public section
namespace PrefixNeighbors
open Finset

/-- **The depth-$d$ prefix of a width-$n$ key drops its last $n-d$ bits.**
Leading zeros count toward the common width. Reading beyond that width leaves the full key.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and prefixes, pp. 6–7; Exercise 20, binary value, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
prefixes and binary values. Defined here. -/
def pre (n d x : Nat) := x/2^(n-d)

/-- **A key is isolated when no other dictionary entry has its observed prefix.**
Indices, not numerical gaps, identify the immediate neighbors in the sorted dictionary.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and prefixes, pp. 6–7; Exercise 20, binary value, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
word prefixes. Defined here. -/
abbrev Alone {m : Nat} (key : Fin m → Nat) (n d : Nat) (i : Fin m) :=
  ∀ j,pre n d (key j)=pre n d (key i) → j=i

/-- **Neighbors test prefix isolation, and nonsingleton buckets give the total read cost.**
For distinct increasing equal-width binary keys, the first identifying depth for each
entry is the number of proper depths where it still has a competitor. Summing over all
entries charges the full size of each nonsingleton bucket once at each such depth.
A singleton needs no bits; an empty dictionary has total cost zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and prefixes, pp. 6–7; Exercise 20, binary value, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary key and prefix semantics. Proved here. -/
theorem cost {m n : Nat} (key : Fin m → Nat) (sorted : StrictMono key)
    (width : ∀ i, key i < 2 ^ n) :
    let depth := fun i => ((range n).filter (fun d => ¬Alone key n d i)).card
    let bucket := fun d v => (univ : Finset (Fin m)).filter (fun i => pre n d (key i)=v)
    (∀ i,pre n 0 (key i)=0) ∧
    (∀ d i,Alone key n d i ↔ ∀ j : Fin m,(j.val+1=i.val ∨ i.val+1=j.val) →
      pre n d (key j)≠pre n d (key i)) ∧
    (∀ i d,Alone key n d i ↔ depth i≤d) ∧
    (∑ i,depth i)=∑ d ∈ range n,∑ v ∈ (univ.image fun i => pre n d (key i)),
      if 1<(bucket d v).card then (bucket d v).card else 0 := by
  classical
  intro depth bucket
  have neighbor (d i) : Alone key n d i ↔ ∀ j : Fin m,(j.val+1=i.val ∨ i.val+1=j.val) →
      pre n d (key j)≠pre n d (key i) := by
    constructor
    · intro h j adj eq; have := h j eq; subst j; omega
    · intro h j eq; by_contra diff
      have mono : Monotone (fun i => pre n d (key i)) :=
        fun _ _ le => Nat.div_le_div_right (sorted.monotone le)
      rcases lt_or_gt_of_ne diff with lt|lt
      · let z : Fin m := ⟨i.val-1,by omega⟩; have jz : j ≤ z := by change j.val ≤ i.val-1; omega
        have zi : z ≤ i := by change i.val-1 ≤ i.val; omega
        apply h z (Or.inl (by dsimp [z]; omega))
        exact le_antisymm (mono zi) (eq.symm.le.trans (mono jz))
      · let z : Fin m := ⟨i.val+1,by omega⟩; have zj : z ≤ j := by change i.val+1 ≤ j.val; omega
        have iz : i ≤ z := by change i.val ≤ i.val+1; omega
        exact h z (Or.inr rfl) (le_antisymm ((mono zj).trans_eq eq) (mono iz))
  have monot (i : Fin m) {d e : Nat} (le : d≤e) (h : Alone key n d i) : Alone key n e i := by
    intro j eq; apply h; let t := (n-d)-(n-e)
    have factor : n-d=(n-e)+t := by dsimp [t]; omega
    have both := congrArg (· / 2^t) eq
    simpa only [pre,Nat.div_div_eq_div_mul,←pow_add,←factor] using both
  have last (i : Fin m) : Alone key n n i := by
    intro j eq; apply sorted.injective; simpa [pre] using eq
  have first (i : Fin m) (d : Nat) : Alone key n d i ↔ depth i≤d := by
    have existsD : ∃ e,Alone key n e i := ⟨n,last i⟩
    let t := Nat.find existsD
    have atT : Alone key n t i := Nat.find_spec existsD
    have yes (e : Nat) : Alone key n e i ↔ t≤e :=
      ⟨fun h => Nat.find_min' existsD h,fun le => monot i le atT⟩
    have bound := (yes n).1 (last i)
    have b : (range n).filter (fun e => ¬Alone key n e i)=range t := by ext e; simp [yes]; omega
    change Alone key n d i ↔ ((range n).filter (fun e => ¬Alone key n e i)).card≤d
    rw [b,card_range]; exact yes d
  refine ⟨fun i => by simpa only [pre,Nat.sub_zero] using Nat.div_eq_of_lt (width i),neighbor,
    first,?_⟩
  let heavy := fun d i => 1<(bucket d (pre n d (key i))).card
  have test (d i) : ¬Alone key n d i ↔ heavy d i := by
    have own : i ∈ bucket d (pre n d (key i)) := by simp [bucket]
    rw [show heavy d i ↔ ∃ j ∈ bucket d (pre n d (key i)),j≠i by
      constructor
      · intro h; by_contra! no
        have sub : bucket d (pre n d (key i)) ⊆ {i} := by intro j h; simpa using no j h
        have := card_le_card sub; simp at this; dsimp [heavy] at h; omega
      · rintro ⟨j,hj,ne⟩; apply one_lt_card.mpr; exact ⟨j,hj,i,own,ne⟩]
    simp [Alone,bucket]
  change (∑ i,((range n).filter (fun d => ¬Alone key n d i)).card)=_
  conv_lhs => arg 2; ext i; rw [card_filter]; simp only [test]
  rw [sum_comm]; apply sum_congr rfl; intro d _
  have group := sum_fiberwise_of_maps_to (s:=(univ : Finset (Fin m)))
    (t:=univ.image (fun i => pre n d (key i)))
    (g:=fun i => pre n d (key i)) (fun i _ => mem_image_of_mem _ (mem_univ i))
    (fun i => if heavy d i then 1 else 0)
  rw [←group]; apply sum_congr rfl; intro v _
  change (∑ i ∈ bucket d v,if heavy d i then 1 else 0)=_
  have eqSum := sum_congr (s₁:=bucket d v) rfl (fun i (m : i ∈ bucket d v) =>
    show (if heavy d i then (1:Nat) else 0)=(if 1<(bucket d v).card then 1 else 0) by
      dsimp only [heavy]; rw [(mem_filter.mp m).2])
  rw [eqSum]; split_ifs <;> simp

end PrefixNeighbors
