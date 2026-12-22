/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Discrete-time systems with periodic inputs

For a periodic input stream, each full period applies the same state map. Iterating that map
computes the states at period boundaries. The input prefix then determines the state at an
offset from any boundary. Periodic input alone does not make the state trajectory repeat
after the supplied period: that happens exactly when the one-period map fixes the initial state.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Run the first `period` inputs from the supplied state. The map describes each full period
when the input stream repeats every `period` steps. -/
def periodMap (S : Cslib.FLTS X U) (input : ℕ → U) (period : ℕ) (x : X) : X :=
  trajectory S x input period

private theorem periodic_shift (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (period : ℕ)
    (hperiod : ∀ n, input (n + period) = input n) (k : ℕ) :
    (fun n => trajectory S x input (period * k + n)) =
      trajectory S (trajectory S x input (period * k)) input := by
  have hinput (k n : ℕ) : input (period * k + n) = input n := by
    induction k with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ k ih => rw [Nat.mul_succ, Nat.add_right_comm, hperiod, ih]
  apply eq_trajectory_of_recurrence S (trajectory S x input (period * k)) input
  · rw [Nat.add_zero]
  · intro n
    rw [← Nat.add_assoc, trajectory_succ, hinput]

/-- At the end of `k` full periods, the trajectory has applied the same period map `k` times. -/
theorem trajectory_period_mul (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (period : ℕ)
    (hperiod : ∀ n, input (n + period) = input n) (k : ℕ) :
    trajectory S x input (period * k) = (periodMap S input period)^[k] x := by
  induction k with
  | zero => rw [Nat.mul_zero, trajectory_zero, Function.iterate_zero_apply]
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply']
    exact (congrFun (periodic_shift S x input period hperiod k) period).trans
      (congrArg (periodMap S input period) ih)

/-- A trajectory at an offset after `k` periods is obtained by first iterating the period map
and then running the input prefix of that length. The offset need not be less than a period. -/
theorem trajectory_period_mul_add (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (period : ℕ)
    (hperiod : ∀ n, input (n + period) = input n) (k offset : ℕ) :
    trajectory S x input (period * k + offset) =
      trajectory S ((periodMap S input period)^[k] x) input offset :=
  (congrFun (periodic_shift S x input period hperiod k) offset).trans
    (congrArg (fun y => trajectory S y input offset)
      (trajectory_period_mul S x input period hperiod k))

/-- Under periodic input, the entire state trajectory repeats after a period exactly when the
initial state returns to itself after one period. -/
theorem trajectory_periodic_iff_periodMap_eq (S : Cslib.FLTS X U) (x : X)
    (input : ℕ → U) (period : ℕ) (hperiod : ∀ n, input (n + period) = input n) :
    (∀ n, trajectory S x input (n + period) = trajectory S x input n) ↔
      periodMap S input period x = x := by
  constructor
  · intro h
    simpa only [periodMap, Nat.zero_add, trajectory_zero] using h 0
  · intro h n
    have hs := congrFun (periodic_shift S x input period hperiod 1) n
    rw [Nat.mul_one] at hs
    rw [Nat.add_comm n period]
    exact hs.trans (congrArg (fun y => trajectory S y input n) h)

end ControlTheory
