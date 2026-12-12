/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A single-tape binary successor with its head reset -/

@[expose] public section

namespace HeadSuccessor

/-- **Four phases of a binary successor head.**
The control seeks the right blank, propagates a carry towards the left, rewinds to the
left boundary, or stops. The stopped configuration makes no further transitions.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise specifies increment with the head returned; these phases implement it. -/
inductive Phase where | seek | carry | rewind | done deriving DecidableEq, Repr

/-- **Fenced tape at a head boundary.**
The two lists are the written row on the left (nearest first) and on the right (forward
order) of the boundary. A rightward step crosses the first right cell; a leftward one
crosses the first left cell. At either end the missing cell is blank.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The zipper implements the single tape; phases below specify which side is scanned. -/
structure Tape where
  phase : Phase
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

/-- **One local head action on the binary row.**
Seeking crosses one bit to the right; at the end the control switches to carry. Carry reads
the nearest left bit: replace one by zero and continue, or replace zero by one and rewind.
At the left blank, an outstanding carry writes a new leading one. Rewind crosses the
remaining prefix to the left; completion leaves the head boundary before the first bit.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The transition and clock conventions are supplied here. -/
def tick : Tape → Tape
  | ⟨.seek,l,b::r⟩ => ⟨.seek,b::l,r⟩
  | ⟨.seek,l,[]⟩ => ⟨.carry,l,[]⟩
  | ⟨.carry,true::l,r⟩ => ⟨.carry,l,false::r⟩
  | ⟨.carry,false::l,r⟩ => ⟨.rewind,l,true::r⟩
  | ⟨.carry,[],r⟩ => ⟨.done,[],true::r⟩
  | ⟨.rewind,b::l,r⟩ => ⟨.rewind,l,b::r⟩
  | ⟨.rewind,[],r⟩ => ⟨.done,[],r⟩
  | t@⟨.done,_,_⟩ => t

/-- **Run for a specified number of local actions.**
Zero fuel leaves the given control and tapes unchanged. At positive fuel perform one action
and use the remaining fuel from the new configuration.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The bound counts actions in this boundary-based implementation. -/
def run : Nat → Tape → Tape
  | 0,t => t
  | n+1,t => run n (tick t)

private def increment : List Bool → List Bool
  | [] => [true]
  | true :: xs => false :: increment xs
  | false :: xs => true :: xs

private theorem seek_all (r l : List Bool) (fuel : Nat) :
    run (r.length+1+fuel) ⟨.seek,l,r⟩ = run fuel ⟨.carry,r.reverse ++ l,[]⟩ := by
  induction r generalizing l with
  | nil => simp [run,tick,Nat.add_comm 1 fuel]
  | cons b r ih =>
    rw [List.length_cons,show r.length+1+1+fuel = (r.length+1+fuel)+1 by omega]
    simpa [run,tick,List.reverse_cons,List.append_assoc] using ih (b::l)

private theorem unwind (l r : List Bool) : run (l.length+1) ⟨.rewind,l,r⟩ =
    ⟨.done,[],l.reverse ++ r⟩ := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih => simpa [run,tick,List.reverse_cons,List.append_assoc] using ih (b::r)

private theorem propagate (l r : List Bool) : run (l.length+1) ⟨.carry,l,r⟩ =
    ⟨.done,[],(increment l).reverse ++ r⟩ := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih => cases b with
    | false =>
      simpa [run,tick,increment,List.reverse_cons,List.append_assoc] using unwind l (true::r)
    | true => simpa [run,tick,increment,List.reverse_cons,List.append_assoc] using ih (false::r)

private def leValue : List Bool → Nat
  | [] => 0
  | b :: w => b.toNat + 2*leValue w

private theorem inc_val (w : List Bool) : leValue (increment w) = leValue w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [leValue,increment,ih] <;> omega

/-- **The finished tape holds the big-endian successor with the head reset.**
For any binary row of length $n$, including padded inputs and the empty zero row, after
$2n+2$ boundary actions the control is stopped before the entire output. Its unsigned
big-endian value is one more than the input value. The exact row is obtained by propagating
the low-order carry; a row of ones therefore acquires a new leading bit. This counts local
boundary actions, not the states or cycle count of another Turing machine model.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The prescribed output and head position are verified here under the stated encoding. -/
theorem result (w : List Bool) : ∃ out, run (2*w.length+2) ⟨.seek,[],w⟩ = ⟨.done,[],out⟩ ∧
    out.reverse.foldr (fun b z => b.toNat+2*z) 0 =
      w.reverse.foldr (fun b z => b.toNat+2*z) 0+1 := by
  have fold_eq (l : List Bool) : l.foldr (fun b z => b.toNat+2*z) 0 = leValue l := by
    induction l with
    | nil => rfl
    | cons b xs ih => simp [leValue,ih]
  refine ⟨(increment w.reverse).reverse,?_,?_⟩
  · rw [show 2*w.length+2 = w.length+1+(w.reverse.length+1) by simp; omega,seek_all]
    simpa using propagate w.reverse []
  · simp [fold_eq,inc_val]

end HeadSuccessor
