/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Integer propagation of probabilistic configuration mass -/

@[expose] public section
namespace CoinMass

/-- **One transfer of multiplicities across two labeled successors.**
For each destination sum the contributions from both coin outcomes of every source.
Different bits leading to the same state must be counted twice; a stopped configuration
can be represented by two self loops. The coefficients count tapes rather than probabilities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §§7.1 and 7.10 and Chapter 7 exercises, Exercise 7 with hint, pp. 116, 129–130 and
132–133, <https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the
dynamic-programming hint with integer counts. -/
def transfer {Q : Type*} [Fintype Q] [DecidableEq Q] (step : Q → Bool → Q) (a : Q → Nat) (r : Q) :=
  ∑ q, ((if step q false = r then a q else 0) + (if step q true = r then a q else 0))

/-- **Propagate the starting mass for a fixed horizon.**
Zero steps retain the given mass vector. A positive step applies the two-successor transfer
before the remaining steps. A point mass is the usual initial configuration.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §§7.1 and 7.10 and Chapter 7 exercises, Exercise 7 with hint, pp. 116, 129–130 and
132–133, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the finite-state
counting recursion for the suggested decision method. -/
def propagate {Q : Type*} [Fintype Q] [DecidableEq Q] (step : Q → Bool → Q) :
    Nat → (Q → Nat) → Q → Nat
  | 0,a => a
  | t+1,a => propagate step t (transfer step a)

/-- **All coin tapes of a fixed finite length.**
Take the two possible first bits and append every tape of one shorter length to each.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §§7.1 and 7.10 and Chapter 7 exercises, Exercise 7 with hint, pp. 116, 129–130 and
132–133, <https://theory.cs.princeton.edu/complexity/book.pdf>. These finite tapes are the
equiprobable choices for the counting calculation. -/
def tapes : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (tapes n).map (false::·) ++ (tapes n).map (true::·)
private def ways {Q : Type*} [DecidableEq Q] (s : Q → Bool → Q) (n : Nat) (q r : Q) :=
  ((tapes n).map (List.foldl s q)).count r
private theorem recurrence {Q : Type*} [DecidableEq Q] (s : Q → Bool → Q) (n : Nat) (q r : Q) :
    ways s (n+1) q r = ways s n (s q false) r + ways s n (s q true) r := by
  simp [ways,tapes,List.map_map,Function.comp_def]

/-- **The dynamic program counts exactly the fair-bit executions reaching each state.**
For arbitrary initial multiplicities on a finite state set, each initial state contributes its
multiplicity times
the number of length-$t$ bit words reaching the specified destination. Total multiplicity
is scaled by $2^t$, including when distinct bits give identical transitions. For unit
initial mass this gives acceptance probability by summing accepting counts and dividing
by $2^t$; a majority decision may compare integers instead.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §§7.1 and 7.10 and Chapter 7 exercises, Exercise 7 with hint, pp. 116, 129–130 and
132–133, <https://theory.cs.princeton.edu/complexity/book.pdf>. This establishes the finite
dynamic-programming identity underlying the exercise, not the full uniform space-to-time
inclusion. -/
theorem counts {Q : Type*} [Fintype Q] [DecidableEq Q] (step : Q → Bool → Q)
    (t : Nat) (a : Q → Nat) :
    (∀ r, propagate step t a r = ∑ q, a q *
      (((tapes t).map (List.foldl step q)).count r)) ∧
    (∑ r, propagate step t a r) = 2^t * ∑ q, a q := by
  have combine (v g : Q → Nat) : (∑ r, transfer step v r * g r) =
      ∑ q, v q*(g (step q false)+g (step q true)) := by
    simp only [transfer,Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
    intro q _; simp [add_mul,Finset.sum_add_distrib,ite_mul,mul_add]
  have exactCount (n : Nat) (v : Q → Nat) (r : Q) : propagate step n v r =
      ∑ q, v q*ways step n q r := by
    induction n generalizing v with
    | zero =>
      have init (q : Q) : ways step 0 q r = if q=r then 1 else 0 := by
        by_cases h : q=r <;> simp [ways,tapes,h]
      simp [propagate,init,mul_ite]
    | succ n ih => rw [propagate,ih,combine]; simp only [recurrence]
  refine ⟨exactCount t a,?_⟩
  induction t generalizing a with
  | zero => simp [propagate]
  | succ t ih =>
    have m := combine a (fun _ => 1)
    simp only [mul_one,Nat.reduceAdd,←Finset.sum_mul] at m
    rw [propagate,ih,m,pow_succ]; ring

end CoinMass
