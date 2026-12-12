/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The height and slot capacity of a binary bracketing -/

@[expose] public section
namespace ParseCapacity
open FreeMagma Finset

/-- **The profile records edge height and the number of terminal occurrences.**
A single terminal has height zero and occupies one leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
full binary parse shapes. The paired profile is local. Defined here. -/
def profile : FreeMagma Unit → Nat × Nat
  | .of _ => (0,1) | .mul l r => (max (profile l).1 (profile r).1+1,(profile l).2+(profile r).2)

/-- **An evaluation reserves one slot for the first child's value while evaluating the second.**
Either child may be evaluated first. The bound is an upper bound on slots available,
not an exact occupancy. A terminal needs at least one slot and cannot be spilled.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered binary children. The evaluation schedule is local. Defined here. -/
inductive Runs : Nat → FreeMagma Unit → Prop where
  | leaf (r) : Runs (r+1) (.of ())
  | left {r l t} : Runs (r+1) l → Runs r t → Runs (r+1) (.mul l t)
  | right {r l t} : Runs r l → Runs (r+1) t → Runs (r+1) (.mul l t)

/-- **The two capacities bound exactly the first- and second-evaluated subtrees.**
The zero-register row is empty. At positive budget a leaf is always available and
the next height splits into the current budget and one fewer slot.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
full binary shapes. The capacity recursion is local. Defined here. -/
def cap : Nat → Nat → Nat
  | _,0 => 0 | 0,_+1 => 1 | h+1,r+1 => cap h (r+1)+cap h r

/-- **Every positive leaf count up to the partial binomial sum is attainable under both caps.**
At height at most $h$ with $r$ live slots, the greatest leaf count is the sum of
$\binom{h}{j}$ over $0\le j<r$ when $r>0$. The result is an interval, not only an
extremal bound. With zero slots even a single terminal cannot be evaluated.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
full binary parse shapes. The exact resource region is local. Proved here. -/
theorem region (h r n : Nat) :
    cap h r=(∑ j ∈ range r,h.choose j) ∧
      ((∃ t : FreeMagma Unit,(profile t).1 ≤ h ∧ (profile t).2=n ∧ Runs r t) ↔
        0 < n ∧ n ≤ cap h r) := by
  have form (h r) : cap h r=∑ j ∈ range r,h.choose j := by
    induction h generalizing r with
    | zero => cases r with
      | zero => rfl
      | succ r => rw [sum_range_succ']; simp [cap]
    | succ h ih => cases r with
      | zero => rfl
      | succ r =>
        rw [cap,ih,ih,sum_range_succ' (fun j => (h+1).choose j)]
        simp only [Nat.choose_succ_succ,sum_add_distrib,Nat.choose_zero_right]
        rw [sum_range_succ' (fun j => h.choose j)]; simp; omega
  have pos (h r) : 0 < cap h (r+1) := by
    induction h with | zero => simp [cap] | succ h ih => rw [cap]; omega
  have size (t : FreeMagma Unit) : 0 < (profile t).2 := by
    induction t with
    | ih1 _ => exact Nat.zero_lt_one
    | ih2 l r il ir => change 0 < (profile l).2+(profile r).2; omega
  have bound (h r) (t : FreeMagma Unit) (height : (profile t).1 ≤ h) (ok : Runs r t) :
      (profile t).2 ≤ cap h r := by
    induction h generalizing r t with
    | zero => cases ok with
      | leaf r => rfl
      | left => simp [profile] at height
      | right => simp [profile] at height
    | succ h ih => cases ok with
      | leaf r => change 1 ≤ cap _ _; exact pos ..
      | @left r l t a b =>
        have ht : max (profile l).1 (profile t).1+1 ≤ h+1 := height
        exact Nat.add_le_add (ih _ _ (by omega) a) (ih _ _ (by omega) b)
      | @right r l t a b =>
        have ht : max (profile l).1 (profile t).1+1 ≤ h+1 := height
        change (profile l).2+(profile t).2 ≤ cap h (r+1)+cap h r
        rw [Nat.add_comm (cap h (r+1))]
        exact Nat.add_le_add (ih _ _ (by omega) a) (ih _ _ (by omega) b)
  refine ⟨form ..,⟨?_,?_⟩⟩
  · rintro ⟨t,b,rfl,ok⟩; exact ⟨size t,bound _ _ _ b ok⟩
  · rintro ⟨np,lim⟩; induction h generalizing r n with
    | zero => cases r with
      | zero => simp [cap] at lim; omega
      | succ r => exact ⟨.of (),le_rfl,by change 1=n; simp [cap] at lim; omega,.leaf r⟩
    | succ h ih => cases r with
      | zero => simp [cap] at lim; omega
      | succ r =>
        by_cases one : n=1
        · subst n; exact ⟨.of (),Nat.zero_le _,rfl,.leaf _⟩
        · let x := min (cap h (r+1)) (n-1)
          have non := pos h r; rw [cap] at lim
          have rightPos : 0 < cap h r := by
            cases r with
            | zero => have f := form h 1; simp at f; dsimp [cap] at lim; omega
            | succ r => exact pos ..
          obtain ⟨l,lh,ln,ls⟩ := ih (r+1) x (by dsimp [x]; omega) (min_le_left ..)
          obtain ⟨v,vh,vn,vs⟩ := ih r (n-x) (by dsimp [x]; omega) (by dsimp [x]; omega)
          exact ⟨.mul l v,by simp [profile]; omega,by simp [profile,ln,vn,x],.left ls vs⟩

end ParseCapacity
