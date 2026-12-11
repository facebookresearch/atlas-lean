/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Binary-to-unary expansion with a power-of-two work tape -/

@[expose] public section
namespace WeightedTally

/-- **Traverse a unary source and append the same number of tallies.**
The head of the destination is at its writable end. Each source tally appends one tally
there, leaving the source unchanged. A unary word is stored nearest writable end first.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 5, Exercise 5.5, p. 190,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the
block-copy operation used here to implement the work-tape hint. -/
def copy : List Unit → List Unit → List Unit
  | [],dst => dst
  | _::w,dst => copy w (()::dst)

private theorem copied (u v : List Unit) : copy u v = List.replicate u.length () ++ v := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih => simp [copy,ih,List.replicate_succ',List.append_assoc]

/-- **Consume low-to-high input with explicit work and output words.**
The second tape starts with a block giving the current place value. A set input bit copies
that work block to the third tape; either bit then doubles the work block before continuing.
Return the final work tape, output tape and the number of individual tally appends across
both destinations. Head repositioning and the bit read are not charged as appends.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 5, Exercise 5.5, p. 190,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source suggests
maintaining unary powers of two. The copy protocol and its accounting are defined here. -/
def convert : List Bool → List Unit → List Unit → List Unit × List Unit × Nat
  | [],work,out => (work,out,0)
  | b::bs,work,out =>
    let z := convert bs (copy work work) (if b then copy work out else out)
    (z.1,z.2.1,(1+b.toNat)*work.length+z.2.2)

private def val : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*val bs

private theorem invariant (bs : List Bool) (work out : List Unit) :
    let z := convert bs work out
    z.1.length = work.length*2^bs.length ∧ z.2.1.length = out.length+work.length*val bs ∧
    z.2.2 + work.length + out.length = z.1.length+z.2.1.length := by
  induction bs generalizing work out with
  | nil => simp [convert,val]
  | cons b bs ih =>
    cases b with
    | false =>
      have z := ih (copy work work) out
      simp only [convert,val,copied,pow_succ,List.length_append,List.length_replicate,
        List.length_cons,Bool.toNat_false,Bool.false_eq_true,ite_false] at z ⊢
      obtain ⟨h,j,c⟩ := z; refine ⟨?_,?_,?_⟩ <;> nlinarith
    | true =>
      have z := ih (copy work work) (copy work out)
      simp only [convert,val,copied,pow_succ,List.length_append,List.length_replicate,
        List.length_cons,Bool.toNat_true,ite_true] at z ⊢
      obtain ⟨h,j,c⟩ := z; refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- **Exact unary output and exact tally-append charge.**
Start with one tally on the work tape and no output. After consuming $k$ low-to-high bits,
the third tape contains the binary value in unary, the work tape contains $2^k$ tallies,
and exactly $2^k-1$ scratch appends plus the output length were charged. Zero digits,
leading high zeros and even empty input are permitted in addition to the positive inputs
requested in the exercise. This counts appends, not physical tape-head moves.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 5, Exercise 5.5, p. 190,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This proves the
finite three-word simulation and its stated charge. -/
theorem result (bs : List Bool) :
    let m := bs.foldr (fun b n => b.toNat+2*n) 0
    convert bs [()] [] = (List.replicate (2^bs.length) (),List.replicate m (),2^bs.length-1+m) := by
  intro m; have v (w : List Bool) : w.foldr (fun b n => b.toNat+2*n) 0 = val w := by
    induction w with | nil => rfl | cons b bs ih => simp [val,ih]
  obtain ⟨x,h,c⟩ := invariant bs [()] []
  simp only [List.length_cons,List.length_nil,one_mul,zero_add] at x h c
  have unary (l : List Unit) : l = List.replicate l.length () := by
    induction l with | nil => rfl | cons a l ih => exact congrArg (()::·) ih
  generalize e : convert bs [()] [] = z at x h c ⊢
  obtain ⟨w,o,k⟩ := z; dsimp only at x h c; dsimp only [m]; rw [v]
  have hp : 0 < 2^bs.length := by positivity
  have charge : k = 2^bs.length-1+val bs := by omega
  exact Prod.ext (by simpa [x] using unary w) (Prod.ext (by simpa [h] using unary o) charge)

end WeightedTally
