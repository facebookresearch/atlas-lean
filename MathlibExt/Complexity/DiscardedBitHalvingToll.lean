/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # The low-bit correction in a floor-halving recurrence -/

@[expose] public section
namespace HalvingToll

/-- **Record the successive sizes charged before a floor-halving computation stops.**
A size at most the cutoff incurs no further recursive toll. Each larger size contributes
itself and the next call uses its quotient by two. All charges are in natural units.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 2(e), pp. 31–32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the one-child, input-size toll
recurrence of part (e). -/
def charges (c n : Nat) : List Nat :=
  if c<n then n::charges c (n/2) else []
termination_by n

/-- **Decode a stopping size with a list of discarded low bits, lowest first.**
Each stored digit is reattached after recursively decoding the remaining, higher digits.
In the recurrence the list is computed by reducing every charged input modulo two.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 2(e), pp. 31–32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This reconstruction keeps track of the
rounding in integer halving. -/
def decode (top : Nat) : List Nat → Nat
  | [] => top | b::bs => 2*decode top bs+b

/-- **The exact toll differs from twice the size drop by the discarded one bits.**
Start from a natural size $n$ and stop on first reaching size at most $c$. Let $s$ be
the quotient after all charged halvings. The discarded digits reconstruct $n$ from $s$,
and the sum of charges plus their number of odd sizes is exactly $2(n-s)$. The unit
base cost in the textbook is added once to the toll; its cutoff is ten.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 2(e), pp. 31–32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text asks for an asymptotic
expression. The stopping quotient, reconstruction and exact rounding correction for floor
division are proved here. -/
theorem accounting (c n : Nat) :
    let xs := charges c n
    let s := n / 2^xs.length
    s ≤ c ∧ decode s (xs.map (·%2))=n ∧ xs.sum+(xs.filter (fun x => x%2=1)).length=2*(n-s) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases go : c<n
    · have smaller : n/2<n := by omega
      have inductionResult :=  ih (n/2) smaller
      let xs := charges c (n/2); let s := n/2/2^xs.length
      change s ≤ c ∧ decode s (xs.map (·%2))=n/2 ∧ _ at inductionResult
      rw [charges]; simp only [go,↓reduceIte,List.length_cons,List.sum_cons,List.map_cons,decode]
      have top : n/2^(xs.length+1)=s := by rw [pow_succ',←Nat.div_div_eq_div_mul]
      change _ ≤ c ∧ 2*decode _ (xs.map (·%2))+n%2=n ∧ _
      rw [top,inductionResult.2.1]; refine ⟨inductionResult.1,by omega,?_⟩
      have bound : s ≤ n/2 := Nat.div_le_self ..
      have cost : xs.sum+(xs.filter (fun x => x%2=1)).length=2*(n/2-s) := inductionResult.2.2
      by_cases e : n%2=1 <;> simp [e] <;> dsimp [xs] at cost <;> omega
    · simp [charges,go,Nat.le_of_not_gt go,decode]

end HalvingToll
