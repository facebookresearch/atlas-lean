/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Counting tape bank layouts for interval reads -/

@[expose] public section
namespace WindowBank
open Finset

/-- **A valid layout keeps every earlier bank in the current request window unavailable.**
Store the bank list in reverse address order. For address $j$, the number $h(j)$
of preceding addresses to protect is its distance to the earliest cell sharing a
requested interval with it (zero if none). Those addresses form a suffix because
all requests are intervals.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. The bank-window condition is local. Defined here. -/
def Fits {B : Type*} (h : Nat → Nat) : List B → Prop
  | [] => True | b::w => b ∉ w.take (h w.length) ∧ Fits h w

/-- **An arbitrary family of interval requests produces a suffix window with bounded growth.**
The left endpoint is the earliest cell in a request also containing the new address,
or that address itself. Thus every intermediate earlier address conflicts, and no
address strictly further left conflicts.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
consecutive tape positions. The workload reduction is local. Proved here. -/
theorem windows (R : Finset (Nat × Nat)) :
    let start := fun j => (insert j ((R.filter (fun p => p.1≤j ∧ j≤p.2)).image Prod.fst)).min'
      (insert_nonempty ..)
    (∀ j i, i < j → (start j ≤ i ↔ ∃ p ∈ R, p.1 ≤ i ∧ j ≤ p.2)) ∧
      0-start 0=0 ∧ ∀ j,(j+1)-start (j+1)≤(j-start j)+1 := by
  intro start
  have le j : start j≤j := min'_le _ _ (mem_insert_self ..)
  have witness j (h : start j<j) : ∃ p ∈ R,p.1=start j ∧ j≤p.2 := by
    have m := min'_mem (insert j ((R.filter (fun p => p.1≤j ∧ j≤p.2)).image Prod.fst))
      (insert_nonempty ..); change start j ∈ _ at m
    obtain ⟨p,pm,e⟩ := mem_image.mp ((mem_insert.mp m).resolve_left h.ne)
    exact ⟨p,(mem_filter.mp pm).1,e,(mem_filter.mp pm).2.2⟩
  have small j p (m : p ∈ R) (a : p.1≤j) (b : j≤p.2) : start j≤p.1 :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨m,a,b⟩)))
  constructor
  · intro j i ij; constructor
    · intro h; obtain ⟨p,m,e,b⟩ := witness j (h.trans_lt ij); exact ⟨p,m,e ▸ h,b⟩
    · rintro ⟨p,m,a,b⟩; exact (small j p m (a.trans ij.le) b).trans a
  · refine ⟨Nat.zero_sub _,?_⟩; intro j; by_cases h : start (j+1)≤j
    · obtain ⟨p,m,e,b⟩ := witness (j+1) (by omega)
      have l := small j p m (by omega) (by omega); omega
    · have := le (j+1); omega

/-- **Every valid prefix has exactly the bank count minus the protected width many extensions.**
The protected width starts at zero and grows by at most one on moving right: any
interval covering two earlier cells also covers the intervening cell. Thus the
protected suffix always has distinct bank names. Multiplication gives the entire
layout count and a necessary and sufficient bank budget, even for an empty tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered cells. The layout enumeration is local. Proved here. -/
theorem census (h : Nat → Nat) (zero : h 0 = 0) (grow : ∀ j, h (j + 1) ≤ h j + 1) (m n : Nat) :
    let rows : Nat → Finset (List (Fin m)) := Nat.rec {[]}
      (fun j L => L.biUnion (fun w => (univ \ (w.take (h j)).toFinset).image (·::w)))
    (∀ j w,w ∈ rows j ↔ w.length=j ∧ Fits h w) ∧
      (rows n).card=∏ j ∈ range n,(m-h j) ∧ ((rows n).Nonempty ↔ ∀ j<n,h j<m) := by
  classical
  intro rows
  have bound j : h j≤j := by induction j with | zero => omega | succ j ih => have := grow j; omega
  have members j (w : List (Fin m)) : w ∈ rows j ↔ w.length=j ∧ Fits h w := by
    induction j generalizing w with
    | zero => cases w <;> simp [rows,Fits]
    | succ j ih =>
      change w ∈ (rows j).biUnion _ ↔ _; cases w with
      | nil => simp [ih,Fits]
      | cons b w => simp [ih,Fits]; grind
  have distinct (w : List (Fin m)) (ok : Fits h w) : (w.take (h w.length)).Nodup := by
    induction w with
    | nil => simp
    | cons b w ih =>
      obtain ⟨fresh,tail⟩ := ok; have good := List.nodup_cons.mpr ⟨fresh,ih tail⟩
      have pref :=  List.take_prefix (h (b::w).length) (b::w.take (h w.length))
      apply List.Sublist.nodup _ good
      have eq : (b::w).take (h (b::w).length)=(b::w.take (h w.length)).take (h (b::w).length) := by
        cases e : h (b::w).length with
        | zero => simp
        | succ k => have gr := grow w.length; change h (w.length+1)=k+1 at e
                    simp [List.take_take,min_eq_left (show k≤h w.length by omega)]
      rw [eq]; exact pref.sublist
  have count j : (rows j).card=∏ a ∈ range j,(m-h a) := by
    induction j with
    | zero => simp [rows]
    | succ j ih =>
      let extn := fun w : List (Fin m) => (univ \ (w.take (h j)).toFinset).image (·::w)
      have dis : (↑(rows j) : Set (List (Fin m))).PairwiseDisjoint extn := by
        intro w _ v _ ne; apply disjoint_left.mpr; intro z zm vm
        obtain ⟨_,_,rfl⟩ := mem_image.mp zm; obtain ⟨_,_,eq⟩ := mem_image.mp vm
        exact ne (List.cons.inj eq).2.symm
      change ((rows j).biUnion extn).card=_; rw [card_biUnion dis,prod_range_succ,←ih]
      apply sum_const_nat; intro w m'; obtain ⟨len,ok⟩ := (members j w).1 m'
      have nd := distinct w ok; rw [len] at nd
      dsimp only [extn]; rw [card_image_of_injective _ (fun _ _ e => (List.cons.inj e).1),
        ←compl_eq_univ_sdiff,card_compl,List.toFinset_card_of_nodup nd,List.length_take,len]
      simp [min_eq_left (bound j)]
  refine ⟨members,count n,?_⟩; rw [←card_ne_zero,count,prod_ne_zero_iff]
  simp [Nat.sub_eq_zero_iff_le]

end WindowBank
