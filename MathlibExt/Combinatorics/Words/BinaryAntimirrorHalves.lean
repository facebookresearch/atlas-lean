/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Binary antimirrors are determined by their left halves -/

@[expose] public section
namespace AntiMirror

/-- **Reverse a binary word and exchange its two letters.**
The result is the reverse of the word with every letter negated (`false` and `true`
exchanged).

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 6 and 8(d), pp. 9–10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This combines the
two string operations compared in the exercise. -/
def flipRev (w : List Bool) := w.reverse.map (!·)

/-- **List every binary half of length $n$ exactly once.**
Defined by recursion: at length $0$ the list is `[[]]`; at length $n+1$ it is the list at
length $n$ with `false` prefixed to each word, in order, followed by the same list with
`true` prefixed to each word, in order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 6 and 8(d), pp. 9–10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These are the
independent positions in the fixed-word enumeration. -/
def halves : Nat → List (List Bool)
  | 0 => [[]] | n+1 => (halves n).map (false::·) ++ (halves n).map (true::·)

/-- **Complete a left half into an antimirror.**
Append its reverse-complement; thus bits at equally distant positions from the two ends
differ. There is no central symbol to choose, because neither binary letter is its own flip.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 6 and 8(d), pp. 9–10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This construction
uses complement and reversal from the lecture. -/
def complete (u : List Bool) := u++flipRev u

/-- **A reverse-complement fixed word has one free half and no free center.**
For every binary word of length $2n$, the list of completions contains it exactly when
it is fixed. That list is duplicate free and has $2^n$ entries. Every fixed word, without
an assumed length, has equally many zeros and ones and hence even length. The empty word
is the unique completion at $n=0$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 6 and 8(d), pp. 9–10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for commutation of reversal and complement. The fixed-point classification and exact count are
proved here, not stated in the exercise. -/
theorem census (n : Nat) (w : List Bool) :
    let xs := (halves n).map complete
    (w ∈ xs ↔ w.length=2*n ∧ flipRev w=w) ∧ xs.Nodup ∧ xs.length=2^n ∧
    (flipRev w=w → w.count false=w.count true ∧ Even w.length) := by
  have twice (s : List Bool) : flipRev (flipRev s)=s := by
    simp [flipRev,List.map_reverse,List.map_map,Function.comp_def]
  have cat (u v : List Bool) : flipRev (u++v)=flipRev v++flipRev u := by simp [flipRev]
  have len (s) : (flipRev s).length=s.length := by simp [flipRev]
  have enum (k : Nat) : (∀ u, u ∈ halves k ↔ u.length=k) ∧ (halves k).Nodup ∧
      (halves k).length=2^k := by
    induction k with
    | zero => simp [halves,List.length_eq_zero_iff]
    | succ k ih =>
      refine ⟨?_,?_,?_⟩
      · intro u; cases u with
        | nil => simp [halves]
        | cons b u => cases b <;> simp [halves,ih.1]
      · rw [halves,List.nodup_append]; refine ⟨ih.2.1.map (fun _ _ e => (List.cons.inj e).2),
          ih.2.1.map (fun _ _ e => (List.cons.inj e).2),?_⟩
        intro x h y g; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp g; simp
      · simp [halves,pow_succ,ih.2.2]; omega
  have inject : Function.Injective complete := by
    intro x y e; have h := congrArg List.length e; simp [complete,len] at h
    have k : x.length=y.length := by omega
    have t := congrArg (List.take x.length) e; simpa [complete,k] using t
  intro xs; refine ⟨?_,(enum n).2.1.map inject,by simp [xs,(enum n).2.2],?_⟩
  · constructor
    · rintro h; obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
      simp [complete,cat,twice,len,(enum n).1 u |>.1 m,two_mul]
    · rintro ⟨l,fix⟩; let u := w.take n; let v := w.drop n
      have e : u++v=w := List.take_append_drop ..
      have lu : u.length=n := by simp [u,l]; omega
      have lv : v.length=n := by simp [v,l]; omega
      have f : flipRev v++flipRev u=u++v := by rw [←cat,e,fix]
      have tail := congrArg (List.drop n) f
      have g : flipRev u=v := by simpa [List.drop_append,len,lu,lv] using tail
      exact List.mem_map.mpr ⟨u,(enum n).1 u |>.2 lu,by simp [complete,g,e]⟩
  · intro fix; have count (s : List Bool) : (s.map (!·)).count false=s.count true := by
                    induction s with | nil => rfl | cons b s ih => cases b <;> simp [ih]
    have z := congrArg (List.count false) fix; simp [flipRev,count] at z
    have both (s : List Bool) : s.count false+s.count true=s.length := by
      induction s with | nil => rfl | cons b s ih => cases b <;> simp <;> omega
    exact ⟨z.symm,⟨w.count false,by have := both w; omega⟩⟩

end AntiMirror
