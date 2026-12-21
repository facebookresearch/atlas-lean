/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic

/-! # Halving with one scratch counter and a finite parity flag -/

@[expose] public section
namespace CounterHalf

/-- **Finite control for draining, transferring and finishing.**
Three phases of the halving control, draining, restoring and done, each carrying a Boolean flag.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercises 5 and 6(a), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This control
implements the halving subroutine in the counter simulation hint. -/
inductive Phase where | drain (odd : Bool) | restore (odd : Bool) | done (odd : Bool)
  deriving Repr, DecidableEq

/-- **One simultaneous unit-counter transition.**
In the draining phase decrement the main counter and increment scratch on every second
decrement. At zero switch phases. Transfer back by moving one unit per tick, then halt.
A finished control keeps its flag and leaves both counters unchanged.
The tests examine only whether a counter is zero, never its remainder or quotient.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercises 5 and 6(a), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These unit changes
implement one of the register primitives with a scratch counter. -/
def tick : Phase × Nat × Nat → Phase × Nat × Nat
  | (.drain b,0,y) => (.restore b,0,y)
  | (.drain b,x+1,y) => (.drain (!b),x,y+b.toNat)
  | (.restore b,x,0) => (.done b,x,0)
  | (.restore b,x,y+1) => (.restore b,x+1,y)
  | (.done b,x,y) => (.done b,x,y)

/-- **The quotient, parity and cleared scratch are ready at exactly the stated tick.**
Starting with $n$ in the main counter, zero scratch and even control, the first finished
configuration occurs after $n+\lfloor n/2\rfloor+2$ ticks. Its main counter is the quotient
and its flag is the low bit. The two extra ticks are the zero tests that change phases.
All earlier ticks have unfinished control, including for inputs zero and one.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercises 5 and 6(a), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for simulation by counters. The exact clock and residual state refer only to this
halve-and-parity implementation, with simultaneous unit changes allowed. -/
theorem finish (n : Nat) :
    let init := (Phase.drain false,n,0)
    let T := n+n/2+2
    tick^[T] init = (.done (decide (n%2=1)),n/2,0) ∧
    ∀ k<T, ∀ b, (tick^[k] init).1 ≠ .done b := by
  have drain (k x y : Nat) (b : Bool) : tick^[k] (.drain b,k+x,y) =
      (.drain (decide ((k+b.toNat)%2=1)),x,y+(k+b.toNat)/2) := by
    induction k generalizing x y b with
    | zero => cases b <;> simp
    | succ k ih =>
      rw [Nat.succ_add,Function.iterate_succ_apply]; change tick^[k] (.drain (!b),k+x,y+b.toNat)=_
      rw [ih]; cases b <;> simp; omega
  have move (k x y : Nat) (b : Bool) : tick^[k] (.restore b,x,k+y)=(.restore b,x+k,y) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add,Function.iterate_succ_apply]; change tick^[k] (.restore b,x+1,k+y)=_
      rw [ih]; congr 2; omega
  intro init T
  have first : tick^[n+1] init=(.restore (decide (n%2=1)),0,n/2) := by
    rw [Function.iterate_succ_apply']; have h := drain n 0 0 false
    simpa [init,tick] using congrArg tick h
  have tail (k : Nat) (h : k ≤ n/2) : tick^[(n+1)+k] init=(.restore (decide (n%2=1)),k,n/2-k) := by
    rw [Nat.add_comm,Function.iterate_add_apply,first]
    simpa [Nat.add_sub_of_le h] using move k 0 (n/2-k) (decide (n%2=1))
  constructor
  · rw [show T=(n+1+n/2)+1 by dsimp [T]; omega,Function.iterate_succ_apply',tail _ le_rfl]
    simp [tick]
  · intro k hk b; by_cases lo : k ≤ n
    · have h := drain k (n-k) 0 false
      rw [show k+(n-k)=n by omega] at h
      change (tick^[k] (.drain false,n,0)).1 ≠ .done b; rw [h]; simp
    · have h : k-(n+1) ≤ n/2 := by dsimp [T] at hk; omega
      rw [show k=(n+1)+(k-(n+1)) by omega,tail _ h]; simp

end CounterHalf
