/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Delayed copy for a rightward tape shift -/

@[expose] public section
namespace PrefixTapeShift

/-- **Finite control and tape of the moving shift transducer.**
In the copying phase the three lists hold the delay buffer (oldest first), the written
prefix (nearest cell first), and the unread input. A stopped state records the tape left
of the head in nearest-first order. For a fixed delay and finite alphabet there are finitely
many possible buffers, so a buffer can be held in finite control.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.1, pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These lists
implement the delayed-cell shift described in the lecture. -/
inductive State (A : Type*) where
  | copying (buffer left right : List A)
  | stopped (left : List A)
  deriving DecidableEq, Repr

/-- **One rightward read and write.**
With a nonempty delay, consume the next input symbol, emit the oldest buffered symbol at
the current cell, and enqueue the consumed symbol. On the blank suffix flush the remaining
buffer in order. At zero delay copy input cells unchanged. The stopped state remains fixed.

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

/-- **Bounded action trace of the tape shift.**
After zero actions the state is unchanged; each further action uses the local transducer
step. Padding after a stopped state does not alter the written tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.1, pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the action
clock used for the finite tape proof here. -/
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

/-- **Shifted output and exact complete scanning budget.**
For each prefix buffer $p$ and finite input $w$, starting at the first input cell yields
$p$ followed by $w$, with the head past the final output bit. The clock is $|w|+\max(1,|p|)$:
a nonempty prefix needs exactly its length of flush actions after the input scan; an empty
prefix uses one final halt action. The one-bit zero buffer implements the lecture's machine.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.5.1, pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The full-buffer
invariant and the clock for the generalized shift are proved here. -/
theorem shift {A} (p w : List A) : run (w.length + max 1 p.length) (.copying p [] w) =
    .stopped (p ++ w).reverse := by
  obtain ⟨b,l,h,len,content⟩ := cut w p [] w.length
  simp only [min_self,List.drop_length,List.take_length,List.reverse_nil,
    List.nil_append] at h content
  rw [after_cut,h,←len,flush]
  simpa using congrArg (fun xs => State.stopped xs.reverse) content

end PrefixTapeShift
