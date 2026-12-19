/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Exact transition charges for an early-stopping palindrome sweep -/

@[expose] public section
namespace MirrorSweep

/-- **Render a word from its successive outer endpoint pairs.**
Restrict to even lengths: each pair contributes a left endpoint, the remaining word,
and a right endpoint. Recording pairs from outside inward represents all binary words
of the corresponding even length without a special middle case.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.1, one-tape palindrome algorithm and transition table, pp. 141–142,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These pairs are
inspected in the order used by the one-tape palindrome decider. -/
def word : List (Bool × Bool) → List Bool
  | [] => [] | (a,b)::w => a::(word w++[b])

/-- **Compute the verdict and transition charge of the successive sweeps.**
For a live interval of length $n\ge2$, charge $n+2$ through inspection of its right
endpoint, including the mismatch transition. On equality charge $n-1$ more for returning
to the next left endpoint, then continue. On the empty interval charge one for acceptance.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.1, one-tape palindrome algorithm and transition table, pp. 141–142,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These charges count
transitions into final states in the displayed table. -/
def sweep : List (Bool × Bool) → Bool × Nat
  | [] => (true,1)
  | (a,b)::w => let n := 2*w.length+2
                 if a=b then ((sweep w).1,n+2+(n-1)+(sweep w).2) else (false,n+2)

/-- **Enumerate the equally likely outer-pair choices at even length.**
Each two-bit layer has four possible ordered pairs, two equal and two different. All
inner layers remain independent. The empty list of pairs has one realization.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.1, one-tape palindrome algorithm and transition table, pp. 141–142,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the finite
uniform input model for the cost calculation. -/
def inputs : Nat → List (List (Bool × Bool))
  | 0 => [[]] | n+1 => [(false,false),(false,true),(true,false),(true,true)].flatMap
      (fun p => (inputs n).map (p::·))

/-- **Worst-case time is quadratic but mean time is linear on uniform even binary words.**
For $2m$ letters the maximum charge is $2m^2+3m+1$, attained whenever all endpoint pairs
match. The mean over the $4^m$ choices equals $6m-3+4/2^m$; the displayed integer identity
clears denominators. This includes the empty word and charges only until the first mismatch.
The verdict compares the rendered word with its reversal.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.1, one-tape palindrome algorithm and transition table, pp. 141–142,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source describes
the one-tape machine and gives its quadratic upper bound in §6.1, p. 198. The exact accounting
and uniform average here are derived from its sweeps. -/
theorem cost (w : List (Bool × Bool)) (m : Nat) :
    ((sweep w).1=true ↔ (word w).reverse=word w) ∧
    (sweep w).2 ≤ 2*w.length^2+3*w.length+1 ∧
    ((sweep w).1=true → (sweep w).2=2*w.length^2+3*w.length+1) ∧
    (inputs m).length=4^m ∧
    ((inputs m).map (fun u => (sweep u).2)).sum+3*4^m=4^m*(6*m)+4*2^m := by
  have ends (u : List Bool) (a b : Bool) :
      (a::(u++[b])).reverse=a::(u++[b]) ↔ a=b ∧ u.reverse=u := by
    simp [List.reverse_cons,List.cons_append,eq_comm (a:=b) (b:=a)]; tauto
  have single (u : List (Bool × Bool)) : ((sweep u).1=true ↔ (word u).reverse=word u) ∧
      (sweep u).2 ≤ 2*u.length^2+3*u.length+1 ∧
      ((sweep u).1=true → (sweep u).2=2*u.length^2+3*u.length+1) := by
    induction u with
    | nil => decide
    | cons p u ih =>
      obtain ⟨a,b⟩ := p; obtain ⟨v,bd,eq⟩ := ih
      by_cases h : a=b <;> simp [sweep,word,h] <;> grind
  have len (n) : (inputs n).length=4^n ∧ ∀ u ∈ inputs n, u.length=n := by
    induction n with
    | zero => simp [inputs]
    | succ n ih => simp [inputs,ih.1,pow_succ]; grind
  have total (n) : ((inputs n).map (fun u => (sweep u).2)).sum+3*4^n=4^n*(6*n)+4*2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let T := ((inputs n).map (fun u => (sweep u).2)).sum
      have rep (a b : Bool) : (((inputs n).map ((a,b)::·)).map (fun u => (sweep u).2)).sum=
          (if a=b then (4*n+5)*4^n+T else (2*n+4)*4^n) := by
        rw [List.map_map]; dsimp [Function.comp_def]; by_cases e : a=b
        · have same := List.map_congr_left (l:=inputs n)
              (f:=fun u => (sweep ((a,b)::u)).2) (g:=fun u => (4*n+5)+(sweep u).2)
              (fun u m => by simp [sweep,e,(len n).2 u m]; omega)
          rw [same,List.sum_map_add]; simp [T,e,(len n).1,Nat.mul_comm]
        · have same := List.map_congr_left (l:=inputs n)
              (f:=fun u => (sweep ((a,b)::u)).2) (g:=fun _ => 2*n+4)
              (fun u m => by simp [sweep,e,(len n).2 u m])
          rw [same]; simp [e,(len n).1,Nat.mul_comm]
      simp only [inputs,List.flatMap_cons,List.flatMap_nil,List.map_append,List.sum_append,rep]
      simp [pow_succ] at *; dsimp [T] at *; nlinarith
  exact ⟨(single w).1,(single w).2.1,(single w).2.2,(len m).1,total m⟩

end MirrorSweep
