/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A list-level queue transducer that prepends a buffered prefix

The model below works on lists, not on a Turing machine; it follows the buffering idea of
the delayed-cell shift in Erickson's Lecture 6, §6.5.1. -/

@[expose] public section
namespace PrefixTapeShift

/-- **States of the list-level queue transducer.**
A state is either copying, with three lists: the buffer (oldest first), the output written so
far (most recent first) and the unread input; or stopped, with the output list (most recent
first).

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.1, pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes a Turing machine for the delayed-cell shift; these lists follow its buffering
idea. -/
inductive State (A : Type*) where
  | copying (buffer left right : List A)
  | stopped (left : List A)
  deriving DecidableEq, Repr

/-- **One step of the queue transducer.**
With a nonempty buffer and nonempty input, remove the next input symbol, append the oldest
buffered symbol to the output, and add the removed symbol at the end of the buffer. With empty
input, append the oldest buffered symbol to the output, and stop once the buffer is used up.
With an empty buffer, copy the next input symbol to the output, and stop when the input is
empty. A stopped state is left unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.1, pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the one-cell table and explains buffering a fixed number of symbols. -/
def tick {A : Type*} : State A → State A
  | .copying [] l [] => .stopped l
  | .copying [] l (a::r) => .copying [] (a::l) r
  | .copying (b::bs) l (a::r) => .copying (bs ++ [a]) (b::l) r
  | .copying [b] l [] => .stopped (b::l)
  | .copying (b::c::bs) l [] => .copying (c::bs) (b::l) []
  | .stopped l => .stopped l

/-- **Iterated steps of the queue transducer.**
`run n s` applies `tick` to $s$ exactly $n$ times.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.1, pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This step count is
defined here. -/
def run {A : Type*} : Nat → State A → State A
  | 0,s => s
  | n+1,s => run n (tick s)

private theorem flush {A} (buf left : List A) :
    run (max 1 buf.length) (.copying buf left []) = .stopped (buf.reverse ++ left) := by
  cases buf with
  | nil => rfl
  | cons b bs =>
    induction bs generalizing b left with
    | nil => rfl
    | cons c cs ih => simpa [run,tick,List.reverse_cons,List.append_assoc] using ih (b::left) c

private theorem cut {A} (r buf left : List A) (n : Nat) : ∃ b' l',
    run (min n r.length) (.copying buf left r) =
      .copying b' l' (r.drop n) ∧ b'.length = buf.length ∧
      l'.reverse ++ b' = left.reverse ++ buf ++ r.take n := by
  induction n generalizing buf left r with
  | zero => exact ⟨buf,left,by simp [run]⟩
  | succ n ih => cases r with
    | nil => exact ⟨buf,left,by simp [run]⟩
    | cons a r =>
      cases buf with
      | nil =>
        obtain ⟨b',l',h,hb,he⟩ := ih r [] (a::left)
        exact ⟨b',l',by simpa [run,tick] using h,hb,by simpa [List.append_assoc] using he⟩
      | cons b bs =>
        obtain ⟨b',l',h,hb,he⟩ := ih r (bs ++ [a]) (b::left)
        exact ⟨b',l',by simpa [run,tick] using h,by simpa using hb,
          by simpa [List.append_assoc] using he⟩

private theorem after_cut {A} (s : State A) (m n : Nat) : run (m+n) s = run n (run m s) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add,run,run,ih]

/-- **The queue transducer prepends its buffer.**
For every buffer $p$ and input list $w$, start copying with buffer $p$, empty output and input
$w$. After $|w|+\max(1,|p|)$ steps the run has stopped, and its output is $p$ followed by $w$
(stored most recent first, that is, as the reverse of $p$ followed by $w$).

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.1, pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, describes a Turing
machine for this shift. The list-level statement and its step count are proved here. -/
theorem shift {A} (p w : List A) : run (w.length + max 1 p.length) (.copying p [] w) =
    .stopped (p ++ w).reverse := by
  obtain ⟨b,l,h,len,content⟩ := cut w p [] w.length
  simp only [min_self,List.drop_length,List.take_length,List.reverse_nil,
    List.nil_append] at h content
  rw [after_cut,h,←len,flush]
  simpa using congrArg (fun xs => State.stopped xs.reverse) content

end PrefixTapeShift
