/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Counting complete revolutions through a reduction cascade -/

@[expose] public section
namespace CascadeCount

/-- **Pass a batch of complete turns through successive dividers.**
Each pair stores a positive divisor as its predecessor and the current remainder. Add the
incoming turns, pass the quotient to the next stage, and keep the remainder at this stage.
The result gives the number of output turns and the updated counter settings in input order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 3 and Figure 1.8, p. 32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This discrete counter models complete
revolutions, not the mechanical forces involved. -/
def run : List (Nat × Nat) → Nat → Nat × List (Nat × Nat)
  | [],n => (n,[])
  | (r,a)::xs,n =>
    let z := run xs ((a+n)/(r+1))
    (z.1,(r,(a+n)%(r+1))::z.2)

/-- **Input-turn equivalents of the accumulated remainder and one output turn.**
The first component is the mixed-radix value of the stored residues, starting at the input
end; the second is the product of the positive stage divisors. The empty train has scale one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 3 and Figure 1.8, p. 32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The product expresses repeated speed
reduction; the residue model is supplied here. -/
def account : List (Nat × Nat) → Nat × Nat
  | [] => (0,1)
  | (r,a)::xs => (a+(r+1)*(account xs).1,(r+1)*(account xs).2)

private theorem ledger (xs : List (Nat × Nat)) (n : Nat) :
    let z := run xs n
    (account z.2).2 = (account xs).2 ∧ (account z.2).1 < (account xs).2 ∧
      (account xs).1+n = (account z.2).1 + (account xs).2*z.1 := by
  induction xs generalizing n with
  | nil => simp [account,run]
  | cons x xs ih =>
    obtain ⟨r,a⟩ := x
    obtain ⟨same,small,exactCount⟩ := ih ((a+n)/(r+1))
    have rem := Nat.mod_lt (a+n) (Nat.succ_pos r)
    have div := Nat.mod_add_div (a+n) (r+1)
    simp only [run,account]; refine ⟨by rw [same],?_,?_⟩
    · have h := Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt small); nlinarith
    · have h := congrArg ((r+1)*·) exactCount; nlinarith

/-- **Batch counts satisfy a quotient law even across an intermediate stop.**
For arbitrary initial counters and two consecutive batches, the sum of the delivered turns
is the quotient of the initial stored value plus both input batches by the original scale.
The first batch leaves the remainder as its new stored value. Starting with zero residues,
the first output therefore occurs at exactly the product of the divisors.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 3 and Figure 1.8, p. 32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source poses a question about slow
motion. The batch identity and the first completed-turn threshold are local consequences of
this integral model. -/
theorem batches (xs : List (Nat × Nat)) (n m : Nat) :
    let z := run xs n
    let t := run z.2 m
    (account z.2).1 = ((account xs).1+n)%(account xs).2 ∧
    z.1+t.1 = ((account xs).1+n+m)/(account xs).2 ∧
    ((account xs).1 = 0 → (0 < z.1 ↔ (account xs).2 ≤ n)) := by
  obtain ⟨eq,h,v⟩ := ledger xs n
  obtain ⟨_,h',v'⟩ := ledger (run xs n).2 m
  rw [eq] at h' v'
  have pos := Nat.zero_lt_of_lt h
  have one : ((account xs).1+n)/(account xs).2 = (run xs n).1 := by
    rw [v,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,zero_add]
  constructor
  · rw [v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  constructor
  · have both : (account xs).1+n+m = (account (run (run xs n).2 m).2).1 +
        (account xs).2*((run xs n).1+(run (run xs n).2 m).1) := by rw [v]; nlinarith
    rw [both,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h',zero_add]
  · intro zero; rw [zero,zero_add] at one; rw [←one,Nat.div_pos_iff]; simp [pos]

end CascadeCount
