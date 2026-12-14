/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Restricting a discrete-time system to invariant states

A state region closed under a specified set of inputs carries a system on the two subtypes.
The induced trajectory and observations agree with the original ones on the same input stream.
Conversely, any original stream whose inputs are all permitted lifts to this subsystem.
-/

@[expose] public section

namespace ControlTheory

variable {X U O : Type*} {S : Cslib.FLTS X U} {region : Set X} {allowed : Set U}

/-- Restrict the system to an invariant state region and to the inputs preserving it. -/
def invariantSubsystem (S : Cslib.FLTS X U) (region : Set X) (allowed : Set U)
    (closed : ∀ (x : region) (u : allowed), S.tr x.val u.val ∈ region) :
    Cslib.FLTS region allowed :=
  ⟨fun x u => ⟨S.tr x.val u.val, closed x u⟩⟩

/-- The inclusion sends a restricted update to the original update. -/
@[simp] theorem invariantSubsystem_tr_val
    (closed : ∀ (x : region) (u : allowed), S.tr x.val u.val ∈ region)
    (x : region) (u : allowed) :
    ((invariantSubsystem S region allowed closed).tr x u).val = S.tr x.val u.val := rfl

/-- Projecting every state of the restricted run recovers the original trajectory. -/
theorem trajectory_invariantSubsystem_val
    (closed : ∀ (x : region) (u : allowed), S.tr x.val u.val ∈ region)
    (x : region) (input : ℕ → allowed) (n : ℕ) :
    (trajectory (invariantSubsystem S region allowed closed) x input n).val =
      trajectory S x.val (fun k => (input k).val) n := by
  induction n with
  | zero => rw [trajectory_zero, trajectory_zero]
  | succ n ih => rw [trajectory_succ, invariantSubsystem_tr_val, trajectory_succ, ih]

/-- Reading a state after inclusion yields the original observation at each time. -/
theorem observations_invariantSubsystem
    (closed : ∀ (x : region) (u : allowed), S.tr x.val u.val ∈ region)
    (observe : X → O) (x : region) (input : ℕ → allowed) :
    observations (invariantSubsystem S region allowed closed) (fun y => observe y.val) x input =
      observations S observe x.val (fun k => (input k).val) := by
  funext n
  rw [observations_apply, observations_apply, trajectory_invariantSubsystem_val]

/-- Closure under each allowed update is equivalent to staying inside the region for every
allowed input stream and start. For the converse, test the first step of a constant stream. -/
theorem invariantSubsystem_closed_iff :
    (∀ (x : region) (u : allowed), S.tr x.val u.val ∈ region) ↔
      ∀ (x : region) (input : ℕ → allowed) (n : ℕ),
        trajectory S x.val (fun k => (input k).val) n ∈ region := by
  constructor
  · intro closed x input n
    rw [← trajectory_invariantSubsystem_val closed x input n]
    exact (trajectory (invariantSubsystem S region allowed closed) x input n).property
  · intro h x u
    simpa only [trajectory_succ, trajectory_zero] using h x (fun _ => u) 1

/-- At a fixed horizon, a restricted run ends at `y` exactly when an original run with
pointwise allowed inputs ends at its underlying state. The endpoint is in the region by type. -/
theorem exists_trajectory_invariantSubsystem_eq_iff
    (closed : ∀ (x : region) (u : allowed), S.tr x.val u.val ∈ region)
    (x y : region) (n : ℕ) :
    (∃ input : ℕ → allowed, trajectory (invariantSubsystem S region allowed closed) x input n = y) ↔
      ∃ input : ℕ → U, (∀ k, input k ∈ allowed) ∧ trajectory S x.val input n = y.val := by
  constructor
  · rintro ⟨input, h⟩
    exact ⟨fun k => (input k).val, fun k => (input k).property,
      (trajectory_invariantSubsystem_val closed x input n).symm.trans (congrArg Subtype.val h)⟩
  · rintro ⟨input, hin, h⟩
    let restricted (k : ℕ) : allowed := ⟨input k, hin k⟩
    exact ⟨restricted,
      Subtype.ext ((trajectory_invariantSubsystem_val closed x restricted n).trans h)⟩

end ControlTheory
