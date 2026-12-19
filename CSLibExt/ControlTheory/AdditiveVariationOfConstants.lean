/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Variation of constants for time-varying additive updates

The homogeneous propagator composes the state maps in chronological order, starting at an
arbitrary absolute time. Along a forced run, a forcing term added at step `j` first appears in
the state at `j + 1`, so only the later state maps act on that term. The formula needs no
inverse for those maps and makes no assumption about how the forcing depends on the input.
-/

@[expose] public section

open scoped BigOperators

namespace ControlTheory

variable {X U : Type*} [AddCommMonoid X]

/-- Compose `n` successive additive updates beginning at absolute time `t`. -/
def additivePropagator (A : ℕ → X →+ X) (t : ℕ) : ℕ → X →+ X
  | 0 => AddMonoidHom.id X
  | n + 1 => (A (t + n)).comp (additivePropagator A t n)

/-- Adjacent propagators compose in time order. -/
theorem additivePropagator_add (A : ℕ → X →+ X) (t m n : ℕ) :
    additivePropagator A t (m + n) =
      (additivePropagator A (t + m) n).comp (additivePropagator A t m) := by
  ext x
  induction n with
  | zero => rfl
  | succ n ih =>
    change A (t + (m + n)) (additivePropagator A t (m + n) x) =
      A (t + m + n) (additivePropagator A (t + m) n (additivePropagator A t m x))
    rw [← Nat.add_assoc, ih]
    rfl

/-- The solution of a forced additive recurrence. Here `B` takes an absolute time and the
input assigned to that time, while `run` starts at absolute time `t`. -/
theorem additive_variation_of_constants (A : ℕ → X →+ X) (B : ℕ → U → X)
    (input : ℕ → U) (run : ℕ → X) (t : ℕ)
    (step : ∀ n, run (n + 1) = A (t + n) (run n) + B (t + n) (input (t + n))) (n : ℕ) :
    run n = additivePropagator A t n (run 0) +
      ∑ j ∈ Finset.range n,
        additivePropagator A (t + (j + 1)) (n - (j + 1)) (B (t + j) (input (t + j))) := by
  induction n with
  | zero => simp [additivePropagator]
  | succ n ih =>
    rw [step, ih, map_add, map_sum, Finset.sum_range_succ]
    have extend : ∀ j ∈ Finset.range n,
        A (t + n) (additivePropagator A (t + (j + 1)) (n - (j + 1))
          (B (t + j) (input (t + j)))) =
        additivePropagator A (t + (j + 1)) (n + 1 - (j + 1))
          (B (t + j) (input (t + j))) := by
      intro j hj
      have h : j < n := Finset.mem_range.mp hj
      have length : n + 1 - (j + 1) = n - (j + 1) + 1 := by omega
      have time : t + (j + 1) + (n - (j + 1)) = t + n := by omega
      rw [length]
      change _ = A (t + (j + 1) + (n - (j + 1)))
        (additivePropagator A (t + (j + 1)) (n - (j + 1)) (B (t + j) (input (t + j))))
      rw [time]
    rw [Finset.sum_congr rfl extend, Nat.sub_self]
    change (_ + _) + _ = _ + (_ + _)
    rw [add_assoc]
    rfl

/-- Store absolute time with the state so that the time-varying update uses the usual
input-driven trajectory API. The state component is the second coordinate. -/
def additiveClockSystem (A : ℕ → X →+ X) (B : ℕ → U → X) : Cslib.FLTS (ℕ × X) U :=
  ⟨fun s u => (s.1 + 1, A s.1 s.2 + B s.1 u)⟩

/-- The time-varying state trajectory is the homogeneous response plus the propagated forcing. -/
theorem trajectory_additiveClockSystem (A : ℕ → X →+ X) (B : ℕ → U → X)
    (input : ℕ → U) (t n : ℕ) (x : X) :
    (trajectory (additiveClockSystem A B) (t, x) (fun j => input (t + j)) n).2 =
      additivePropagator A t n x + ∑ j ∈ Finset.range n,
        additivePropagator A (t + (j + 1)) (n - (j + 1)) (B (t + j) (input (t + j))) := by
  let S := additiveClockSystem A B
  let T := trajectory S (t, x) (fun j => input (t + j))
  have clock (j : ℕ) : (T j).1 = t + j := by
    induction j with
    | zero => simp only [T, trajectory_zero, Nat.add_zero]
    | succ j ih =>
      have next := congrArg Prod.fst (trajectory_succ S (t, x) (fun k => input (t + k)) j)
      change (T (j + 1)).1 = (T j).1 + 1 at next
      rw [next, ih, Nat.add_assoc]
  have update (j : ℕ) : (T (j + 1)).2 = A (t + j) (T j).2 + B (t + j) (input (t + j)) := by
    have next := congrArg Prod.snd (trajectory_succ S (t, x) (fun k => input (t + k)) j)
    change (T (j + 1)).2 = A (T j).1 (T j).2 + B (T j).1 (input (t + j)) at next
    rwa [clock j] at next
  have init : (T 0).2 = x := congrArg Prod.snd (trajectory_zero S (t, x) (fun j => input (t + j)))
  simpa only [init] using additive_variation_of_constants A B input (fun j => (T j).2) t update n

end ControlTheory
