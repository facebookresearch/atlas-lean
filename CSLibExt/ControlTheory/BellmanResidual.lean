/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Finite-horizon Bellman residual certificates

Along a run, a stage cost plus the change of a time-indexed potential is a one-step
residual. With terminal cost equal to the last potential, the total cost is the
initial potential plus the sum of the residuals. Upper residual bounds for a selected
run and lower residual bounds for a comparison run give a finite-horizon cost bound.
The potentials need not come from exact value iteration.
-/

@[expose] public section

namespace ControlTheory

open Finset

variable {X U C : Type*} [AddCommGroup C]

/-- The finite score includes the `n` costs before the `n` transitions and the terminal cost. -/
def finiteTrajectoryScore (S : Cslib.FLTS X U) (cost : ℕ → X → U → C)
    (terminal : X → C) (x : X) (input : ℕ → U) (n : ℕ) : C :=
  (∑ k ∈ range n, cost k (trajectory S x input k) (input k)) +
    terminal (trajectory S x input n)

/-- The one-step cost plus the potential after the update, minus the current potential. -/
def bellmanResidual (S : Cslib.FLTS X U) (cost : ℕ → X → U → C)
    (V : ℕ → X → C) (k : ℕ) (x : X) (u : U) : C :=
  cost k x u + V (k + 1) (S.tr x u) - V k x

/-- When the terminal cost is the horizon's potential, the residuals telescope exactly. -/
theorem finiteTrajectoryScore_eq_initial_add_residuals (S : Cslib.FLTS X U)
    (cost : ℕ → X → U → C) (V : ℕ → X → C) (x : X) (input : ℕ → U) (n : ℕ) :
    finiteTrajectoryScore S cost (V n) x input n =
      V 0 x + ∑ k ∈ range n, bellmanResidual S cost V k (trajectory S x input k) (input k) := by
  induction n with
  | zero => simp [finiteTrajectoryScore]
  | succ n ih =>
    have step : finiteTrajectoryScore S cost (V (n + 1)) x input (n + 1) =
        finiteTrajectoryScore S cost (V n) x input n +
          bellmanResidual S cost V n (trajectory S x input n) (input n) := by
      simp only [finiteTrajectoryScore, bellmanResidual, sum_range_succ, trajectory_succ S x input]
      abel
    rw [step, ih, sum_range_succ, add_assoc]

variable [PartialOrder C] [IsOrderedAddMonoid C]

/-- Two runs from the same state can be compared by adding the upper residual allowances
for the selected run and the lower allowances for the comparison run. Only the residuals
along the realized runs, at indices strictly below the horizon, are constrained. -/
theorem finiteTrajectoryScore_le_of_residual_bounds (S : Cslib.FLTS X U)
    (cost : ℕ → X → U → C) (V : ℕ → X → C) (x : X) (selected other : ℕ → U)
    (n : ℕ) (upper lower : ℕ → C)
    (selectedUpper : ∀ k < n,
      bellmanResidual S cost V k (trajectory S x selected k) (selected k) ≤ upper k)
    (otherLower : ∀ k < n,
      -lower k ≤ bellmanResidual S cost V k (trajectory S x other k) (other k)) :
    finiteTrajectoryScore S cost (V n) x selected n ≤
      finiteTrajectoryScore S cost (V n) x other n + ∑ k ∈ range n, (upper k + lower k) := by
  rw [finiteTrajectoryScore_eq_initial_add_residuals S cost V x selected n,
    finiteTrajectoryScore_eq_initial_add_residuals S cost V x other n, add_assoc, ← sum_add_distrib]
  apply add_le_add le_rfl
  refine sum_le_sum fun k hk => ?_
  have inside := mem_range.mp hk
  have covers : 0 ≤ bellmanResidual S cost V k (trajectory S x other k) (other k) + lower k := by
    simpa only [neg_add_cancel] using add_le_add (otherLower k inside) (le_refl (lower k))
  calc
    _ ≤ upper k := selectedUpper k inside
    _ = 0 + upper k := (zero_add _).symm
    _ ≤ (bellmanResidual S cost V k (trajectory S x other k) (other k) + lower k) + upper k :=
      add_le_add covers le_rfl
    _ = _ := by ac_rfl

/-- A run with zero residual at every used step is optimal if all available transitions
have nonnegative residual. No finiteness or minimizer-existence assumption is needed:
the specified run itself witnesses attainment. -/
theorem finiteTrajectoryScore_optimal_of_zero_residual (S : Cslib.FLTS X U)
    (cost : ℕ → X → U → C) (V : ℕ → X → C) (x : X) (selected : ℕ → U) (n : ℕ)
    (nonnegative : ∀ k < n, ∀ y u, 0 ≤ bellmanResidual S cost V k y u)
    (tight : ∀ k < n,
      bellmanResidual S cost V k (trajectory S x selected k) (selected k) = 0)
    (other : ℕ → U) :
    finiteTrajectoryScore S cost (V n) x selected n ≤
      finiteTrajectoryScore S cost (V n) x other n := by
  simpa using finiteTrajectoryScore_le_of_residual_bounds S cost V x selected other n
    (fun _ => 0) (fun _ => 0) (fun k hk => (tight k hk).le)
    (fun k hk => by simpa using nonnegative k hk _ _)

end ControlTheory
