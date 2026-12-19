/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Minimum signed transfers on a circular tape -/

@[expose] public section
namespace RingShift
open Finset

/-- **A transfer batch crosses each edge a prescribed number of times in either direction.**
At cell $j$ the outgoing count minus the incoming count is its required net loss.
Cut the ring at a named edge; index the successive edge flows by $0$ through $n$,
requiring the last flow to coincide with the first. The bill counts only the $n$
physical edges. Counter values are signed, so no nonnegativity constraint blocks a move.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies adjacent tape cells. The circular transfer model is local. Defined here. -/
def Fits (n : Nat) (a : Nat → Int) (p q : Nat → Nat) :=
  let f := fun i => (p i:Int)-q i
  f n=f 0 ∧ ∀ i<n,f (i+1)=f i+a i

/-- **Optimal circular flow offsets are exactly the medians of the prefix imbalance.**
The total required change must vanish. Given any integral offset the signed flow is
unique on the ring; the least bill for that offset is the sum of absolute deviations
of the prefix imbalances from it. A median has at most half the edges strictly on
each side. Every such offset attains the global minimum, including tied medians.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. This is the circular earth-mover median formula. Proved here. -/
theorem least (n : Nat) (a : Nat → Int) :
    let P := fun k => ∑ j ∈ range k,a j
    let cost := fun (p q : Nat → Nat) => ∑ j ∈ range n,(p j+q j:Int)
    let loss := fun h : Int => ∑ j ∈ range n,|P j-h|
    ( (∃ p q,Fits n a p q) ↔ P n=0) ∧ (P n=0 → ∀ h,
      IsLeast {b | ∃ p q,Fits n a p q ∧ (q 0:Int)-p 0=h ∧ cost p q=b} (loss h)) ∧
      ∀ h, (∀ k,loss h≤loss k) ↔
        2*((range n).filter (fun j => P j<h)).card≤n ∧
          2*((range n).filter (fun j => h<P j)).card≤n := by
  intro P cost loss
  have net p q (f : Fits n a p q) k (kn : k≤n) : (p k:Int)-q k=P k+((p 0:Int)-q 0) := by
    induction k with
    | zero => simp [P]
    | succ k ih => have e := f.2 k (by omega); dsimp only at e
                   rw [e,ih (by omega)]; dsimp [P]; rw [sum_range_succ]; ring
  have zero p q (f : Fits n a p q) : P n=0 := by
    have l := net p q f n le_rfl; have e := f.1; dsimp only at e; omega
  have attain (h : Int) (z : P n=0) : ∃ p q,Fits n a p q ∧ (q 0:Int)-p 0=h ∧ cost p q=loss h := by
    let k := fun i => P i-h; let p := fun i => (k i).toNat; let q := fun i => (-(k i)).toNat
    have sub i : (p i:Int)-q i=k i := by dsimp [p,q]; omega
    have add i : (p i:Int)+q i=|k i| := by dsimp [p,q]; rw [abs_eq_max_neg]; omega
    have at0 : P 0=0 := by simp [P]
    refine ⟨p,q,⟨by dsimp only; rw [sub,sub]; simp [k,z,at0],?_⟩,
      by have s := sub 0; dsimp [k] at s; omega,?_⟩
    · intro i _; dsimp only; rw [sub,sub]; dsimp [k,P]; rw [sum_range_succ]; ring
    · exact sum_congr rfl (fun i _ => add i)
  refine ⟨⟨fun ⟨p,q,f⟩ => zero p q f,
    fun z => by obtain ⟨p,q,f,_,_⟩ := attain 0 z; exact ⟨p,q,f⟩⟩,?_,?_⟩
  · intro z h; refine ⟨attain h z,?_⟩; rintro b ⟨p,q,f,off,rfl⟩; apply sum_le_sum; intro i m
    have l := net p q f i (mem_range.mp m).le; change |P i-h|≤_; rw [abs_le]; omega
  · let cnt := fun h : Int => ((range n).filter (fun j => P j≤h)).card
    have diff h : loss (h+1)-loss h=2*(cnt h:Int)-n := by
      dsimp only [loss]; rw [←sum_sub_distrib]; have term j : |P j-(h+1)|-|P j-h|=
          2*(if P j≤h then (1:Int) else 0)-1 := by
        split_ifs <;> rw [abs_eq_max_neg,abs_eq_max_neg] <;> omega
      simp_rw [term]; rw [sum_sub_distrib,←mul_sum,sum_boole]; simp [cnt]
    have inc {u v : Int} (e : u≤v) : cnt u≤cnt v := card_le_card (fun j m =>
      mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans e⟩)
    have convex h : (∀ k,loss h≤loss k) ↔ loss h≤loss (h+1) ∧ loss h≤loss (h-1) := by
      refine ⟨fun all' => ⟨all' _,all' _⟩,?_⟩; rintro ⟨r,l⟩ k
      have right (t : Nat) : loss h≤loss (h+t) := by
        induction t with
        | zero => simp
        | succ t ih => have d := diff (h+t); have dh := diff h; have c := inc (show h≤h+t by omega)
                       push_cast; rw [←add_assoc]; omega
      have left (t : Nat) : loss h≤loss (h-t) := by
        induction t with
        | zero => simp
        | succ t ih => have d := diff (h-t-1); have dh := diff (h-1)
                       rw [show h-t-1+1=h-t by omega] at d; rw [sub_add_cancel] at dh
                       have c := inc (show h-t-1≤h-1 by omega); push_cast; rw [←sub_sub]; omega
      by_cases hk : h≤k
      · simpa only [show h+((k-h).toNat:Int)=k by omega] using right (k-h).toNat
      · simpa only [show h-((h-k).toNat:Int)=k by omega] using left (h-k).toNat
    intro h; rw [convex]; have d := diff h; have e := diff (h-1); rw [sub_add_cancel] at e
    have lo : cnt (h-1)=((range n).filter (fun j => P j<h)).card := by
      dsimp only [cnt]; apply congrArg card; ext j; simp only [mem_filter]
      exact and_congr_right (fun _ => by omega)
    have hi : cnt h+((range n).filter (fun j => h<P j)).card=n := by
      have eq := card_filter_add_card_filter_not (s:=range n) (fun j => P j≤h)
      simpa [cnt] using eq
    omega

end RingShift
