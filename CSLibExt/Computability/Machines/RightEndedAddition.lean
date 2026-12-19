/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Head positions in two-tape binary addition -/

@[expose] public section

namespace RightEndedAdder

private def digit (a b c : Bool) := xor (xor a b) c
private def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

/-- **Configurations of a columnwise two-tape adder.**
During addition the first and third lists contain the unvisited parts of the two rows, low
bits first. The second list contains the visited first-tape suffix, high bits first; the
last list contains the written sum suffix in the same order. The finite control holds one
carry bit. During the return sweep the first tape is parked at the left edge and the second
moves right. A stopped configuration stores the first row high-first and the sum low-first,
so the heads face the first bit and the last bit of their respective rows.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise specifies these endpoints; this zipper representation is local. -/
inductive State where
  | add (c : Bool) (x keep y out : List Bool)
  | back (keep out passed : List Bool)
  | stop (keep result : List Bool)
  deriving DecidableEq, Repr

/-- **One bounded local action on the two tape rows.**
Consume at most one bit from each operand and write one sum bit to the second tape. A blank
on an exhausted operand contributes zero. Once both are exhausted, insert the outstanding
carry if necessary and move the second head back across the result. A stopped state is fixed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The transition table and its per-column cost are defined here. -/
@[no_expose] def tick : State → State
  | .add c (a::x) k (b::y) o => .add (carry a b c) x (a::k) y (digit a b c :: o)
  | .add c (a::x) k [] o => .add (carry a false c) x (a::k) [] (digit a false c :: o)
  | .add c [] k (b::y) o => .add (carry false b c) [] k y (digit false b c :: o)
  | .add c [] k [] o => .back k (if c then true :: o else o) []
  | .back k (a::o) p => .back k o (a::p)
  | .back k [] p => .stop k p
  | t@(.stop _ _) => t

/-- **Run the local adder for a given fuel.**
At zero fuel return the current tape configuration without performing an action. Otherwise
take a step and continue with the remaining fuel.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This is the clock convention for the implementation. -/
def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (tick s)

private def bits : List Bool → List Bool → Bool → List Bool
  | [],[],c => if c then [true] else []
  | a::x,[],c => digit a false c :: bits x [] (carry a false c)
  | [],b::y,c => digit false b c :: bits [] y (carry false b c)
  | a::x,b::y,c => digit a b c :: bits x y (carry a b c)
termination_by x y _ => x.length+y.length

private def val : List Bool → Nat
  | [] => 0
  | b::w => b.toNat + 2*val w

private theorem full (a b c : Bool) : (digit a b c).toNat + 2*(carry a b c).toNat =
    a.toNat + b.toNat + c.toNat := by cases a <;> cases b <;> cases c <;> rfl

private theorem value : ∀ (x y : List Bool) (c : Bool), val (bits x y c) = val x + val y + c.toNat
  | [],[],c => by cases c <;> simp [bits,val]
  | a::x,[],c => by
    rw [bits]; simp only [val,value x []]
    have h := full a false c; change _ = a.toNat+0+c.toNat at h; omega
  | [],b::y,c => by
    rw [bits]; simp only [val,value [] y]
    have h := full false b c; change _ = 0+b.toNat+c.toNat at h; omega
  | a::x,b::y,c => by rw [bits,val,value x y]; simp only [val]; linarith [full a b c]
termination_by x y _ => x.length+y.length

private theorem back (k o p : List Bool) : run (o.length+1) (.back k o p) =
    .stop k (o.reverse ++ p) := by
  induction o generalizing p with
  | nil => rfl
  | cons a o ih => simpa [run,tick,List.reverse_cons,List.append_assoc] using ih (a::p)

private theorem sweep (x y : List Bool) (c : Bool) (k o : List Bool) :
    ∃ t ≤ x.length+y.length+1, ∀ n, run (t+n) (.add c x k y o) =
      run n (.back (x.reverse ++ k) ((bits x y c).reverse ++ o) []) := by
  cases x with
  | nil => cases y with
    | nil => refine ⟨1,by simp,?_⟩; intro n; cases c <;> simp [bits,Nat.add_comm 1 n,run,tick]
    | cons b y =>
      obtain ⟨t,h,ih⟩ := sweep [] y (carry false b c) k (digit false b c :: o)
      refine ⟨t+1,by simpa using h,fun n => ?_⟩
      rw [show t+1+n = (t+n)+1 by omega,run,tick,ih]; simp [bits,List.append_assoc]
  | cons a x => cases y with
    | nil =>
      obtain ⟨t,h,ih⟩ := sweep x [] (carry a false c) (a::k) (digit a false c :: o)
      refine ⟨t+1,by simpa using h,fun n => ?_⟩
      rw [show t+1+n = (t+n)+1 by omega,run,tick,ih]; simp [bits,List.append_assoc]
    | cons b y =>
      obtain ⟨t,h,ih⟩ := sweep x y (carry a b c) (a::k) (digit a b c :: o)
      refine ⟨t+1,by simp_all; omega,fun n => ?_⟩
      rw [show t+1+n = (t+n)+1 by omega,run,tick,ih]; simp [bits,List.append_assoc]
termination_by x.length+y.length

/-- **The two-ended addition run preserves the first tape and returns the exact sum.**
Start at the low bits of two nonempty big-endian rows (represented here low-first). There is
a stopped run whose first tape contains the original row at its left edge and whose second
contains their sum at its right edge. More generally, empty inputs count as zero; no
canonical no-leading-zero assumption is needed. The forward phase takes at most one more
than the combined input lengths, followed by one action per result bit and one stop action.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.5, p. 154, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Correctness, head positions and the local action bound are proved here. -/
theorem result (x y : List Bool) : ∃ (out : List Bool) (t : Nat),
    t ≤ x.length+y.length+out.length+2 ∧ run t (.add false x [] y []) = .stop x.reverse out ∧
    out.foldr (fun b z => b.toNat+2*z) 0 =
      x.foldr (fun b z => b.toNat+2*z) 0 + y.foldr (fun b z => b.toNat+2*z) 0 := by
  let out := bits x y false
  obtain ⟨t,h,ih⟩ := sweep x y false [] []
  refine ⟨out,t+(out.length+1),by omega,?_,?_⟩
  · rw [ih]; simp only [List.append_nil]; simpa [out] using back x.reverse out.reverse []
  · have fold_eq (l : List Bool) : l.foldr (fun b z => b.toNat+2*z) 0 = val l := by
      induction l with
      | nil => rfl
      | cons b l ih => simp [val,ih]
    simp [fold_eq,out,value]

end RightEndedAdder
