/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Trajectory agreement on an invariant region

For inputs in a specified set, a forward-invariant region contains every state of a trajectory
starting in it. Two systems with the same state and input types then have identical trajectories
from that region under the permitted streams if and only if their updates agree on the region
for the permitted inputs. Only the first system needs to be assumed invariant.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Each permitted input keeps a state in the region after one transition. -/
def IsStepInvariant (S : Cslib.FLTS X U) (region : Set X) (allowed : Set U) : Prop :=
  ∀ ⦃x u⦄, x ∈ region → u ∈ allowed → S.tr x u ∈ region

/-- A trajectory stays in a step-invariant region if it starts there and uses permitted inputs. -/
theorem IsStepInvariant.trajectory_mem {S : Cslib.FLTS X U} {region : Set X} {allowed : Set U}
    (hS : IsStepInvariant S region allowed) {x : X} (hx : x ∈ region) {input : ℕ → U}
    (hinput : ∀ n, input n ∈ allowed) (n : ℕ) : trajectory S x input n ∈ region := by
  induction n with
  | zero => simpa only [trajectory_zero] using hx
  | succ n ih =>
    rw [trajectory_succ]
    exact hS ih (hinput n)

/-- Update agreement on the invariant region suffices for equality of the two trajectories.
Agreement is only needed for the permitted inputs. -/
theorem IsStepInvariant.trajectory_eq {S T : Cslib.FLTS X U} {region : Set X} {allowed : Set U}
    (hS : IsStepInvariant S region allowed)
    (hagree : ∀ ⦃x u⦄, x ∈ region → u ∈ allowed → S.tr x u = T.tr x u)
    {x : X} (hx : x ∈ region) {input : ℕ → U} (hinput : ∀ n, input n ∈ allowed) :
    trajectory S x input = trajectory T x input := by
  apply eq_trajectory_of_recurrence T x input (trajectory_zero S x input)
  intro n
  rw [trajectory_succ]
  exact hagree (hS.trajectory_mem hx hinput n) (hinput n)

/-- Equality of all permitted trajectories from the region is equivalent to local update
agreement. The converse probes the first transition under a constant permitted input. -/
theorem IsStepInvariant.trajectory_eq_iff {S T : Cslib.FLTS X U} {region : Set X}
    {allowed : Set U} (hS : IsStepInvariant S region allowed) :
    (∀ x ∈ region, ∀ input : ℕ → U, (∀ n, input n ∈ allowed) →
      trajectory S x input = trajectory T x input) ↔
        ∀ x ∈ region, ∀ u ∈ allowed, S.tr x u = T.tr x u := by
  constructor
  · intro h x hx u hu
    have h₁ := congrFun (h x hx (fun _ => u) (fun _ => hu)) 1
    simpa only [trajectory_succ, trajectory_zero] using h₁
  · intro h x hx input hinput
    exact hS.trajectory_eq (fun ⦃_ _⦄ hx' hu => h _ hx' _ hu) hx hinput

end ControlTheory
