/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Replay of a partial step function

A partial step function `f : σ → Option σ` describes a deterministic system that may stop.
`Cslib.StepFunction.runSteps f n x` runs it for exactly `n` steps from `x`, and is absent if a
step is undefined before step `n`. Replay splits at any time, returns exactly the endpoints of
CSLib's exact-length step relation `Relation.RelatesInSteps`, and accounts for a length that
changes by a fixed deletion and a configuration-dependent addition at each step.
-/

@[expose] public section

namespace Cslib.StepFunction

variable {σ : Type*} (f : σ → Option σ)

/-- Execute exactly `n` steps of a partial step function. The result is absent if a step is
undefined before step `n`. -/
def runSteps (n : ℕ) (x : σ) : Option σ :=
  (fun s : Option σ => s.bind f)^[n] (some x)

/-- Extend a run by one step without restarting it from the initial configuration. -/
theorem runSteps_succ (n : ℕ) (x : σ) :
    runSteps f (n + 1) x = (runSteps f n x).bind f :=
  Function.iterate_succ_apply' _ _ _

/-- Splitting finite replay at time `n` neither loses a live configuration nor revives a run
that already stopped. -/
theorem runSteps_add (n k : ℕ) (x : σ) :
    runSteps f (n + k) x = (runSteps f n x).bind (runSteps f k) := by
  induction k with
  | zero => cases runSteps f n x <;> rfl
  | succ k ih =>
    rw [Nat.add_succ, runSteps_succ, ih]
    cases runSteps f n x with
    | none => rfl
    | some z => exact (runSteps_succ f k z).symm

/-- Executable replay returns exactly the endpoints of CSLib's exact-length step relation. -/
theorem runSteps_eq_some_iff (n : ℕ) (x y : σ) :
    runSteps f n x = some y ↔ Relation.RelatesInSteps (fun s t => f s = some t) x y n := by
  induction n generalizing y with
  | zero => simp [runSteps]
  | succ n ih =>
    rw [Relation.RelatesInSteps.succ_iff, runSteps_succ]
    simp only [Option.bind_eq_some_iff, ih]

/-- If each successful step deletes `d` and adds `sel x` to the length `len x`, then over a
successful finite run the final length plus total deletions equals the initial length plus the
amounts added at the preceding configurations. -/
theorem length_of_runSteps (len sel : σ → ℕ) (d : ℕ)
    (hstep : ∀ {x y : σ}, f x = some y → len y + d = len x + sel x) {n : ℕ} {x y : σ}
    (h : runSteps f n x = some y) :
    len y + n * d = len x + ∑ i ∈ Finset.range n, (runSteps f i x).elim 0 sel := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    obtain rfl := Option.some.inj h
    simp
  | succ n ih =>
    rw [runSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    have hprev := ih hz
    have hlast := hstep hy
    rw [Nat.succ_mul, Finset.sum_range_succ, hz]
    simp only [Option.elim_some]
    omega

end Cslib.StepFunction
