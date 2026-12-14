/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Order.Bounds.Basic

/-!
# Sharp order bounds for monotone trajectories

For updates monotone in the state and input together, the trajectories from the smallest
and largest allowed starts, using the respective extremal input streams, bound every
allowed endpoint. Both bounds are achieved. This does not make every intermediate state
reachable.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*} [Preorder X] [Preorder U]

/-- If the update is monotone, ordering the initial states and the inputs strictly before
`n` orders the states at time `n`. -/
theorem trajectory_le_of_input_prefix (S : Cslib.FLTS X U)
    (mono : Monotone (fun p : X × U => S.tr p.1 p.2))
    {a b : X} (start : a ≤ b) (lo hi : ℕ → U) (n : ℕ) (before : ∀ k < n, lo k ≤ hi k) :
    trajectory S a lo n ≤ trajectory S b hi n := by
  induction n with
  | zero => simpa only [trajectory_zero] using start
  | succ n ih =>
    rw [trajectory_succ S a lo n, trajectory_succ S b hi n]
    have states := ih (fun k hk => before k (Nat.lt_succ_of_lt hk))
    exact mono (show (trajectory S a lo n, lo n) ≤ (trajectory S b hi n, hi n) from
      ⟨states, before n (Nat.lt_succ_self n)⟩)

/-- Endpoints at time `n` from an interval of starts and pointwise bounds on the first `n`
inputs. The input streams are total, but the bounds do not constrain their later values. -/
def boundedTrajectoryStates (S : Cslib.FLTS X U) (a b : X) (lo hi : ℕ → U) (n : ℕ) : Set X :=
  {z | ∃ x input, a ≤ x ∧ x ≤ b ∧
    (∀ k < n, lo k ≤ input k ∧ input k ≤ hi k) ∧ trajectory S x input n = z}

/-- The least allowed endpoint is achieved by the lower start and the lower input stream. -/
theorem isLeast_boundedTrajectoryStates (S : Cslib.FLTS X U)
    (mono : Monotone (fun p : X × U => S.tr p.1 p.2)) {a b : X} (start : a ≤ b)
    (lo hi : ℕ → U) (n : ℕ) (ordered : ∀ k < n, lo k ≤ hi k) :
    IsLeast (boundedTrajectoryStates S a b lo hi n) (trajectory S a lo n) := by
  refine ⟨⟨a, lo, le_rfl, start, fun k hk => ⟨le_rfl, ordered k hk⟩, rfl⟩, ?_⟩
  rintro z ⟨x, input, hax, _, hinput, rfl⟩
  exact trajectory_le_of_input_prefix S mono hax lo input n (fun k hk => (hinput k hk).1)

/-- The greatest allowed endpoint is achieved by the upper start and the upper input stream. -/
theorem isGreatest_boundedTrajectoryStates (S : Cslib.FLTS X U)
    (mono : Monotone (fun p : X × U => S.tr p.1 p.2)) {a b : X} (start : a ≤ b)
    (lo hi : ℕ → U) (n : ℕ) (ordered : ∀ k < n, lo k ≤ hi k) :
    IsGreatest (boundedTrajectoryStates S a b lo hi n) (trajectory S b hi n) := by
  refine ⟨⟨b, hi, start, le_rfl, fun k hk => ⟨ordered k hk, le_rfl⟩, rfl⟩, ?_⟩
  rintro z ⟨x, input, _, hxb, hinput, rfl⟩
  exact trajectory_le_of_input_prefix S mono hxb input hi n (fun k hk => (hinput k hk).2)

end ControlTheory
