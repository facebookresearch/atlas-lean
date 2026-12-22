/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Algebra.Group.Basic

/-!
# Cumulative costs of discrete-time trajectories

A cost for the current state and input can be accumulated alongside the original state.
For any finite horizon, the total splits into the cost of a prefix and the cost of its
restarted suffix. Adding a potential difference to each transition changes the total only
by the difference between the terminal and initial potentials.
-/

@[expose] public section

namespace ControlTheory

variable {X U C : Type*}

/-- Total cost of the first `n` transitions, in chronological order. -/
def totalTransitionCost [AddMonoid C] (S : Cslib.FLTS X U) (cost : X → U → C)
    (x : X) (input : ℕ → U) : ℕ → C
  | 0 => 0
  | n + 1 => totalTransitionCost S cost x input n + cost (trajectory S x input n) (input n)

/-- Add a running cost to the state while leaving the original update unchanged. -/
def costSystem [AddMonoid C] (S : Cslib.FLTS X U) (cost : X → U → C) :
    Cslib.FLTS (X × C) U :=
  ⟨fun p u => (S.tr p.1 u, p.2 + cost p.1 u)⟩

/-- The first coordinate is the original trajectory; the second adds the total to its start. -/
theorem trajectory_costSystem [AddMonoid C] (S : Cslib.FLTS X U) (cost : X → U → C)
    (x : X) (initialCost : C) (input : ℕ → U) (n : ℕ) :
    trajectory (costSystem S cost) (x, initialCost) input n =
      (trajectory S x input n, initialCost + totalTransitionCost S cost x input n) := by
  induction n with
  | zero => simp only [trajectory_zero, totalTransitionCost, add_zero]
  | succ n ih =>
    rw [trajectory_succ, ih, trajectory_succ]
    change (_, (initialCost + totalTransitionCost S cost x input n) + _) =
      (_, initialCost + (totalTransitionCost S cost x input n + _))
    rw [add_assoc]

private theorem trajectory_shift_for_cost (S : Cslib.FLTS X U) (x : X) (input : ℕ → U)
    (m n : ℕ) :
    trajectory S (trajectory S x input m) (fun k => input (m + k)) n =
      trajectory S x input (m + n) := by
  induction n with
  | zero => simp only [trajectory_zero, Nat.add_zero]
  | succ n ih =>
    change trajectory S (trajectory S x input m) (fun k => input (m + k)) (n + 1) =
      trajectory S x input ((m + n) + 1)
    rw [trajectory_succ S (trajectory S x input m), trajectory_succ S x, ih]

/-- Split the cost at time `m`, restarting the second segment from the reached state and
shifting the input stream by `m`. Addition need not be commutative. -/
theorem totalTransitionCost_add [AddMonoid C] (S : Cslib.FLTS X U) (cost : X → U → C)
    (x : X) (input : ℕ → U) (m n : ℕ) :
    totalTransitionCost S cost x input (m + n) = totalTransitionCost S cost x input m +
      totalTransitionCost S cost (trajectory S x input m) (fun k => input (m + k)) n := by
  induction n with
  | zero => simp only [totalTransitionCost, add_zero]
  | succ n ih =>
    change totalTransitionCost S cost x input (m + n) +
        cost (trajectory S x input (m + n)) (input (m + n)) =
      totalTransitionCost S cost x input m +
        (totalTransitionCost S cost (trajectory S x input m) (fun k => input (m + k)) n +
          cost (trajectory S (trajectory S x input m) (fun k => input (m + k)) n) (input (m + n)))
    rw [ih, trajectory_shift_for_cost, add_assoc]

/-- Adding the change in a state potential to each cost telescopes to an endpoint term. -/
theorem totalTransitionCost_potential [AddCommGroup C] (S : Cslib.FLTS X U)
    (cost : X → U → C) (potential : X → C) (x : X) (input : ℕ → U) (n : ℕ) :
    totalTransitionCost S (fun y u => cost y u + (potential (S.tr y u) - potential y)) x input n =
      totalTransitionCost S cost x input n +
        (potential (trajectory S x input n) - potential x) := by
  induction n with
  | zero => simp only [totalTransitionCost, trajectory_zero, sub_self, add_zero]
  | succ n ih =>
    simp only [totalTransitionCost, ih, trajectory_succ]
    rw [← sub_add_sub_cancel (potential (S.tr (trajectory S x input n) (input n)))
      (potential (trajectory S x input n)) (potential x)]
    ac_rfl

end ControlTheory
