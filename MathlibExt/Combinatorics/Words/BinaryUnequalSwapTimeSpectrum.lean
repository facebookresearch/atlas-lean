/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
public import MathlibExt.Data.List.AdjacentInversion
public import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

/-! # Exact move budgets for adjacent binary swaps -/

@[expose] public section
namespace SwapClock

private lemma inv_nil : ([] : List Bool).inversionCount = 0 := rfl

private lemma inv_false (s : List Bool) : (false :: s).inversionCount = s.inversionCount := by
  simp [List.inversionCount]

private lemma inv_true (s : List Bool) :
    (true :: s).inversionCount = s.count false + s.inversionCount := by
  simp only [List.inversionCount, List.count_eq_countP]
  congr 1
  apply List.countP_congr
  intro j _
  cases j <;> decide

/-- **A move exchanges unequal adjacent bits, in either direction, without an idle step.**
The surrounding words remain unchanged. In particular a constant word has no move.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 11, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the sorted binary word. Defined here. -/
def Move (s t : List Bool) := ∃ p a v, s=p++a::(!a)::v ∧ t=p++(!a)::a::v

/-- **A trace with the indicated exact budget joins two binary words.**
The budget counts only legal unequal swaps, even when two successive moves undo each other.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 11, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the sorted binary word. Defined here. -/
def Steps : Nat → List Bool → List Bool → Prop
  | 0,s,t => s=t | n+1,s,t => ∃ u, Move s u ∧ Steps n u t

/-- **The inversion count gives the first sorting time and parity gives every later one.**
For a word containing both bits, the possible exact move counts are the inversion count
plus any even number. A word missing one bit, including the empty word, permits only zero
moves. The target is the word with all false letters before all true letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 11, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the sorted binary word. Proved here. -/
theorem spectrum (s : List Bool) (n : Nat) :
    let target := fun w : List Bool =>
      List.replicate (w.count false) false++List.replicate (w.count true) true
    Steps n s (target s) ↔ ∃ k, n=s.inversionCount+2*k ∧ (k=0 ∨ false ∈ s ∧ true ∈ s) := by
  intro target
  let inv := fun w : List Bool => w.inversionCount
  have inv_nil' : inv [] = 0 := inv_nil
  have inv_false' (w : List Bool) : inv (false :: w) = inv w := inv_false w
  have inv_true' (w : List Bool) : inv (true :: w) = w.count false + inv w := inv_true w
  change Steps n s (target s) ↔ ∃ k, n=inv s+2*k ∧ (k=0 ∨ false ∈ s ∧ true ∈ s)
  clear_value inv
  have append (l r : List Bool) : inv (l++r)=inv l+inv r+l.count true*r.count false := by
    induction l with
    | nil => simp [inv_nil']
    | cons b l ih => cases b <;> simp [inv_false',inv_true',ih,Nat.add_mul]; omega
  have single {u v} (h : Move u v) : (inv u=inv v+1 ∨ inv v=inv u+1) ∧ false ∈ u ∧ true ∈ u := by
    obtain ⟨p,a,v,rfl,rfl⟩ := h
    cases a <;> simp [append,inv_false',inv_true',Nat.mul_add] <;> omega
  have cat {a b c : List Bool} (k j : Nat) (l : Steps k a b) (r : Steps j b c) :
      Steps (k+j) a c := by
    induction k generalizing a with
    | zero => change a=b at l; simpa only [Nat.zero_add,l] using r
    | succ k ih => obtain ⟨u,e,f⟩ := l; rw [Nat.succ_add]; exact ⟨u,e,ih f⟩
  have front (c : Bool) {a b} (k : Nat) (h : Steps k a b) : Steps k (c::a) (c::b) := by
    induction k generalizing a with
    | zero => exact congrArg (c::·) h
    | succ k ih => obtain ⟨v,⟨p,d,t,rfl,rfl⟩,r⟩ := h; exact ⟨_,⟨c::p,d,t,rfl,rfl⟩,ih r⟩
  have cross (k : Nat) (w : List Bool) : Steps k (true::(List.replicate k false++w))
      (List.replicate k false++true::w) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ⟨_,⟨[],true,_,rfl,rfl⟩,front false k ih⟩
  have sort (w : List Bool) : Steps (inv w) w (target w) := by
    induction w with
    | nil => rw [inv_nil']; rfl
    | cons b w ih => cases b with
      | false => simpa [target,inv_false',List.replicate_succ] using front false _ ih
      | true => have res := cat _ _ (front true _ ih)
                  (cross (w.count false) (List.replicate (w.count true) true))
                simpa [target,inv_true',List.replicate_succ,Nat.add_comm] using res
  have mono (a : Bool) (k : Nat) : inv (List.replicate k a)=0 := by
    induction k with
    | zero => exact inv_nil'
    | succ k ih => cases a <;> simp_all [List.replicate_succ,List.count_replicate]
  have low {u v} (j : Nat) (run : Steps j u v) : ∃ k, j+inv v=inv u+2*k := by
    induction j generalizing u with
    | zero => exact ⟨0,by rw [show u=v from run]; omega⟩
    | succ j ih => obtain ⟨w,m,r⟩ := run; obtain ⟨k,eq⟩ := ih r; rcases (single m).1 with a|a
                   · exact ⟨k,by omega⟩
                   · exact ⟨k+1,by omega⟩
  constructor
  · intro r; obtain ⟨k,eq⟩ := low n r
    have z : inv (target s)=0 := by simp [target,append,mono,List.count_replicate]
    refine ⟨k,by omega,?_⟩; cases n with
    | zero => left; omega
    | succ n => right; obtain ⟨u,m,_⟩ := r; exact (single m).2
  · rintro ⟨k,rfl,h⟩; by_cases z : k=0
    · simpa [z] using sort s
    · obtain ⟨_,_⟩ := h.resolve_left z
      have m : ∃ u, Move s u := by
        have mixed (x : List Bool) (a : Bool) (has : (!a) ∈ x) : ∃ u, Move (a::x) u := by
          induction x generalizing a with
          | nil => simp at has
          | cons b x ih => by_cases eq : a=b
                           · subst b; obtain ⟨u,p,d,t,e,f⟩ := ih a (by simpa using has)
                             exact ⟨a::u,a::p,d,t,congrArg (a::·) e,congrArg (a::·) f⟩
                           · have e : b=(!a) := by cases a <;> cases b <;> simp_all
                             exact ⟨_,[],a,x,by rw [e]; rfl,rfl⟩
        cases s with | nil => simp_all | cons b x => apply mixed; cases b <;> simp_all
      obtain ⟨u,m⟩ := m; have back : Move u s := by
        obtain ⟨p,b,t,rfl,rfl⟩ := m; exact ⟨p,!b,t,by simp,by simp⟩
      have even (j : Nat) : Steps (2*j) s s := by
        induction j with | zero => rfl | succ j ih => rw [Nat.mul_succ]; exact ⟨u,m,s,back,ih⟩
      simpa [Nat.add_comm] using cat _ _ (even k) (sort s)

end SwapClock
