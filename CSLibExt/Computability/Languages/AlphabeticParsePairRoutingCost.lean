/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-! # Pair-routing costs in ordered full binary parse shapes -/

@[expose] public section
namespace ParseRoute
open Finset

/-- **A full binary shape has one terminal or two ordered nonempty children.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes binary parse trees. Defined here. -/
inductive Shape where | tip | fork (l r : Shape)

/-- **Width counts the consecutive yield positions of the shape.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the terminal yield. Defined here. -/
def width : Shape → Nat | .tip => 1 | .fork l r => width l+width r

/-- **The edge entering an interval separates a pair exactly when one endpoint lies inside.**
The interval contains the integer positions from $a$ up to, but not including, $a+n$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered terminal positions. Defined here. -/
def sep (a n i j : Nat) := decide ((a ≤ i ∧ i<a+n) ↔ ¬(a≤j ∧ j<a+n))

/-- **Path length counts the separating edges of the tree for a pair of leaves.**
Subtrees keep their original offsets. A pair with equal endpoints incurs no edge charge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the underlying binary trees. Defined here. -/
def dist : Shape → Nat → Nat → Nat → Nat
  | .tip,_,_,_ => 0
  | .fork l r,a,i,j => (sep a (width l) i j).toNat+(sep (a+width l) (width r) i j).toNat+
      dist l a i j+dist r (a+width l) i j

/-- **An interval load sums all routed demands crossing the edge entering that interval.**
Nonnegative demands are supplied for ordered pairs. They need not be symmetric.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered leaf positions. Defined here. -/
def load (N : Nat) (d : Nat → Nat → Nat) (a n : Nat) :=
  ∑ i ∈ range N,∑ j ∈ range N,if sep a n i j then d i j else 0

/-- **A split test allocates the remaining bill between the two child intervals.**
The recursion clock limits tree height; the final test uses the leaf count as its clock.
A singleton costs zero. There is no zero-leaf shape.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies the binary parse setting. Defined here. -/
def fits (N : Nat) (d : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | f+1,a,n,B => decide (n=1) || decide (∃ m ∈ range n,0<m ∧ ∃ b ∈ range (B+1),
      let cost := load N d a m+load N d (a+m) (n-m)
      cost+b≤B ∧ fits N d f a m b ∧ fits N d f (a+m) (n-m) (B-(cost+b)))

/-- **The split test decides exactly whether some ordered shape meets the pair-routing budget.**
The objective sums the actual separating-edge distances weighted by the demand of each
ordered pair of the $N$ indexed terminal positions. The test succeeds exactly when
that sum is at most $B$ for some full binary shape on $N$ leaves. Zero demands and
pairs with equal endpoints are permitted. No choice of a leaf
permutation is part of the optimization.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary shapes. Proved here. -/
theorem optimal (N : Nat) (d : Nat → Nat → Nat) (B : Nat) : fits N d N 0 N B ↔
    ∃ t,width t=N ∧ (∑ i ∈ range N,∑ j ∈ range N,d i j*dist t 0 i j)≤B := by
  let total (t : Shape) (a : Nat) := ∑ i ∈ range N,∑ j ∈ range N,d i j*dist t a i j
  have forkCost (l r a) : total (.fork l r) a=
      load N d a (width l)+load N d (a+width l) (width r)+total l a+total r (a+width l) := by
    unfold total load; simp only [dist,Nat.mul_add,sum_add_distrib]
    have term (a b i j) : d i j*(sep a b i j).toNat=(if sep a b i j then d i j else 0) := by
      cases sep a b i j <;> simp
    simp_rw [term]
  have positive (t) : 0<width t := by induction t <;> simp_all [width]
  have sound (f a n b) (h : fits N d f a n b=true) : ∃ t,width t=n ∧ total t a≤b := by
    induction f generalizing a n b with
    | zero => contradiction
    | succ f ih => simp only [fits,Bool.or_eq_true,decide_eq_true_eq,mem_range] at h
                   rcases h with rfl|⟨m,lt,_,c,_,cost,L,R⟩
                   · exact ⟨.tip,rfl,by simp [total,dist]⟩
                   · obtain ⟨l,sz,lc⟩ := ih _ _ _ L; obtain ⟨r,sz',rc⟩ := ih _ _ _ R
                     exact ⟨.fork l r,by simp [width,sz,sz']; omega,by rw [forkCost,sz,sz']; omega⟩
  have complete (t) (f a b) (clock : width t≤f) (ok : total t a≤b) :
      fits N d f a (width t) b=true := by
    induction t generalizing f a b with
    | tip => cases f with | zero => simp [width] at clock | succ f => simp [fits,width]
    | fork l r il ir =>
      have pl := positive l; have pr := positive r; simp only [width] at clock; rw [forkCost] at ok
      cases f with
      | zero => omega
      | succ f => simp only [fits,width,Bool.or_eq_true,decide_eq_true_eq,mem_range]; right
                  refine ⟨width l,by omega,pl,total l a,by omega,?_,?_,?_⟩
                  all_goals try rw [Nat.add_sub_cancel_left]
                  · omega
                  · exact il _ _ _ (by omega) le_rfl
                  · exact ir _ _ _ (by omega) (by omega)
  exact ⟨sound N 0 N B,fun ⟨t,w,h⟩ => w ▸ complete t N 0 B (by omega) h⟩

end ParseRoute
