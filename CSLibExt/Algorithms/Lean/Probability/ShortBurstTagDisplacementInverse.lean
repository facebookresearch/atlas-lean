/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Short burst laws from individual tag movement summaries -/

@[expose] public section
namespace BurstRanks
open Finset

/-- **A tag vanishes if a singleton or one of its two neighboring double bursts hits it.**
The double-burst weight $d_i$ belongs to a burst ending at $i$. The two boundary
weights $d_0$ and $d_n$ are zero on a tape of length $n$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random choices.
The short-burst marginal is local. Defined here. -/
def lost (s d : Nat → ℚ) (i : Nat) := s i+d i+d (i+1)

/-- **A surviving tag shifts left by the full length of a burst strictly to its left.**
A vanished tag contributes zero. This is the unconditional survivor-weighted shift,
not a conditional mean when the chance of surviving is zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random trials.
The compacted-position mean is local. Defined here. -/
def shift (s d : Nat → ℚ) (i : Nat) := ∑ j ∈ range i,(s j+2*d j)

/-- **Integer observations add the deletion indicators and shifts over equally likely bursts.**
Each pair in the list is a starting address and a length; repeated pairs carry
multiplicity. Division by the common list length gives the two mean readings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
choices. The finite burst experiment is local. Defined here. -/
def read (bursts : List (Nat × Nat)) (i : Nat) :=
  ((bursts.map (fun z : Nat × Nat => if z.1 ≤ i ∧ i < z.1+z.2 then (1 : Nat) else 0)).sum,
   (bursts.map (fun z : Nat × Nat => if z.1+z.2 ≤ i then z.2 else 0)).sum)

/-- **Two-cell deletion laws are identifiable, while distinct three-cell laws can be invisible.**
On $n$ tags only the deletion chance and survivor-weighted left shift at each actual
tag are supplied. For bursts of size at most two they fix all allowed interval
weights, hence also the unused probability. The terminal shift is not an extra
measurement. Two five-trial laws on four tags, each always deleting at least one
cell and at most three, show that more general bursts cannot be recovered this way.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
trials. The short-burst inverse and cutoff are local. Proved here. -/
theorem inverse (n : Nat) (s d u v : Nat → ℚ) (left : d 0 = 0 ∧ v 0 = 0)
    (right : d n = 0 ∧ v n = 0) :
    ((∀ i < n,lost s d i=lost u v i ∧ shift s d i=shift u v i) ↔
      ∀ i < n,s i=u i ∧ d i=v i) ∧
      ∃ P Q : List (Nat × Nat),P.length=5 ∧ Q.length=5 ∧ ¬P.Perm Q ∧
        (∀ t ∈ P++Q,0 < t.2 ∧ t.2 ≤ 3 ∧ t.1+t.2 ≤ 4) ∧ ∀ i : Fin 4,read P i=read Q i := by
  have step (x y : Nat → ℚ) i : shift x y (i+1)=shift x y i+x i+2*y i := by
    simp [shift,sum_range_succ,add_assoc]
  have terminal (x y : Nat → ℚ) k : (∑ i ∈ range k,lost x y i)=shift x y k+y k-y 0 := by
    induction k with
    | zero => simp [shift]
    | succ k ih => rw [sum_range_succ,ih,step,lost]; ring
  constructor
  · constructor
    · intro obs
      have end' : shift s d n=shift u v n := by
        have e : (∑ i ∈ range n,lost s d i)=∑ i ∈ range n,lost u v i :=
          sum_congr rfl (fun i m => (obs i (mem_range.mp m)).1)
        rw [terminal,terminal,right.1,right.2,left.1,left.2] at e; linarith
      have all' i (le : i≤n) : shift s d i=shift u v i := by
        by_cases h : i=n; · simpa [h] using end'
        exact (obs i (by omega)).2
      have pairs i (le : i≤n) : d i=v i := by
        induction i with
        | zero => exact left.1.trans left.2.symm
        | succ i ih => have e := all' (i+1) le; rw [step,step] at e
                       have h := (obs i (by omega)).1; dsimp [lost] at h
                       linarith [ih (by omega),all' i (by omega)]
      intro i lt; have e := all' (i+1) (by omega); rw [step,step] at e
      exact ⟨by linarith [all' i lt.le,pairs i lt.le],pairs i lt.le⟩
    · intro same i lt; obtain ⟨si,di⟩ := same _ lt
      have dn : d (i+1)=v (i+1) := by
        by_cases h : i+1=n; · simpa [h] using right.1.trans right.2.symm
        exact (same _ (by omega)).2
      refine ⟨by simp only [lost,si,di,dn],?_⟩; apply sum_congr rfl; intro j m
      obtain ⟨sj,dj⟩ := same j (by have := mem_range.mp m; omega); rw [sj,dj]
  · refine ⟨[(1,1),(1,1),(0,3),(2,2),(2,2)],[(2,1),(3,1),(1,3),(0,2),(1,2)],?_,?_,?_,?_,?_⟩
    all_goals decide

end BurstRanks
