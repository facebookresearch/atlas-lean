/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Cost of a reversed rear stack in a FIFO simulation -/

@[expose] public section
namespace QueueTransfers

/-- **Run a mixed push/pop trace on two stacks and charge elements moved between them.**
Some enqueues its argument, none requests a dequeue. Return a list of replies (one per
pop, with none for empty), the final front and rear stacks, and the total number of
elements transferred by reversals. A rear element is never moved back to the rear.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, deterministic queue simulation, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text uses FIFO
order; this evaluates one concrete stack implementation. -/
def execute {A : Type*} : List (Option A) → List A → List A →
    List (Option A) × List A × List A × Nat
  | [],f,r => ([],f,r,0)
  | some a::ops,f,r => execute ops f (a::r)
  | none::ops,a::f,r => let (ans,u,v,c) := execute ops f r; (some a::ans,u,v,c)
  | none::ops,[],r => let t := r.reverse; let (ans,u,v,c) := execute ops t.tail []
                      (t.head?::ans,u,v,r.length+c)

/-- **Run the same trace on a single abstract FIFO in logical order.**
Here enqueue appends at the back. This reference does not attach a constant-time cost to
list append; it is used only to specify the order of replies and logical contents.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, deterministic queue simulation, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the queue
order in the deterministic generation simulation. -/
def fifo {A : Type*} : List (Option A) → List A → List (Option A) × List A
  | [],f => ([],f) | some a::ops,f => fifo ops (f++[a])
  | none::ops,f => let (ans,u) := fifo ops f.tail; (f.head?::ans,u)

/-- **Transfers telescope exactly, while every pop agrees with the abstract queue.**
For any initial stacks and finite trace, the initial rear length plus the enqueue count
is exactly the number of transferred elements plus the final rear length. Thus one may
charge two stack edits per transferred element without treating a long reversal as one
edit. This is not a clock for an entire Turing-machine simulation.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, deterministic queue simulation, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
schedules nondeterministic configurations in FIFO order. The exact transfer potential and
empty-pop behavior are for the two-stack representation here. -/
theorem ledger {A : Type*} (ops : List (Option A)) (f r : List A) :
    let (ans,u,v,c) := execute ops f r
    fifo ops (f++r.reverse)=(ans,u++v.reverse) ∧ c+v.length=r.length+ops.countP Option.isSome := by
  induction ops generalizing f r with
  | nil => simp [execute,fifo]
  | cons op ops ih => cases op with
    | some a => simpa [execute,fifo,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using ih f (a::r)
    | none => cases f with
      | cons a f =>
        rcases e : execute ops f r with ⟨ans,u,v,c⟩; have h := ih f r; rw [e] at h
        simp [execute,e,fifo,h.1,h.2]
      | nil =>
        rcases e : execute ops r.reverse.tail [] with ⟨ans,u,v,c⟩
        have h := ih r.reverse.tail []; rw [e] at h
        simp [execute,fifo] at h ⊢; grind

end QueueTransfers
