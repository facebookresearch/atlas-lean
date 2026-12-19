/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A modular automaton indexed by inversion counts -/

@[expose] public section
namespace FibonacciInversions

/-- **Count the ordered occurrences of a one before a zero.**
Each pair of positions is counted once, whether adjacent or not. A leading one contributes
one new pair for each later zero; a leading zero creates no new pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 1(u), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This interprets the
subsequence count used as a Fibonacci index. -/
def pairs : List Bool → Nat
  | [] => 0
  | true::w => w.count false + pairs w
  | false::w => pairs w

private theorem period60 (n : Nat) : Nat.fib (n+60)%10 = Nat.fib n%10 ∧
    Nat.fib (n+61)%10 = Nat.fib (n+1)%10 := by
  induction n with
  | zero => norm_num [Nat.fib_zero,Nat.fib_one]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change Nat.fib ((n+60)+2)%10 = Nat.fib (n+2)%10
    rw [Nat.fib_add_two (n := n+60), Nat.fib_add_two (n := n), Nat.add_mod,
      ih.1, ih.2, ←Nat.add_mod]

private theorem reduce (n : Nat) : Nat.fib (n%60)%10 = Nat.fib n%10 := by
  by_cases h : n < 60
  · rw [Nat.mod_eq_of_lt h]
  · have hn : n-60 < n := by omega
    have e := reduce (n-60)
    rw [show (n-60)%60 = n%60 by omega] at e
    rw [← (period60 (n-60)).1,show n-60+60=n by omega] at e; exact e
termination_by n

/-- **A two-counter finite automaton for the Fibonacci digit test.**
Both counters start at zero modulo sixty. A one increments the count of earlier ones;
a zero adds that count to the accumulated number of ordered 10 pairs. A state accepts
when the Fibonacci number indexed by its second counter is four modulo ten.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 1(u), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This transition
system and its modulus are supplied here. -/
def machine : DFA Bool (ZMod 60 × ZMod 60) where
  start := (0,0)
  step p b := if b then (p.1+1,p.2) else (p.1,p.2+p.1)
  accept := {p | Nat.fib p.2.val % 10 = 4}

private theorem scan (w : List Bool) (p : ZMod 60 × ZMod 60) :
    (machine.evalFrom p w).2 = p.2 + (pairs w : ZMod 60) + p.1*(w.count false : ZMod 60) := by
  induction w generalizing p with
  | nil => simp [pairs]
  | cons b w ih => cases b <;> rw [DFA.evalFrom_cons,ih] <;>
      simp [machine,pairs,add_mul,mul_add] <;> ring

/-- **Exact language recognized by the inversion-indexed digit automaton.**
For every binary word, acceptance is equivalent to the Fibonacci number indexed by its
full (unreduced) number of 10 subsequences ending in digit four. The machine remembers only
a pair of residues, even when the number of such subsequences far exceeds the input length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 1(u), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise poses
the language; the periodicity and scanning invariant are proved here. -/
theorem language (w : List Bool) : w ∈ machine.accepts ↔ Nat.fib (pairs w)%10 = 4 := by
  change Nat.fib (machine.evalFrom (0,0) w).2.val % 10 = 4 ↔ _
  rw [scan]; simp [reduce]

end FibonacciInversions
