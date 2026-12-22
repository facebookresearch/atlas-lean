/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Finite-horizon trajectory perturbation

An initial mismatch and time-dependent one-step defects propagate according to the
successive nonnegative gains of the nominal update. Each defect is multiplied only
by the gains of the later steps. Gain zero discards the earlier error budget. The
metric comparison only needs a gain bound at the two realized states at each step.
-/

@[expose] public section

open Finset

namespace ControlTheory

/-- The initial budget is `initial`; update `k` multiplies by `gain k` and adds `defect k`. -/
def perturbationBudget (gain defect : ℕ → NNReal) (initial : NNReal) : ℕ → NNReal
  | 0 => initial
  | k + 1 => gain k * perturbationBudget gain defect initial k + defect k

/-- The contribution of defect `j` is multiplied by the gains strictly after step `j`. -/
theorem perturbationBudget_eq (gain defect : ℕ → NNReal) (initial : NNReal) (n : ℕ) :
    perturbationBudget gain defect initial n =
      (∏ i ∈ Ico 0 n, gain i) * initial +
        ∑ j ∈ range n, (∏ i ∈ Ico (j + 1) n, gain i) * defect j := by
  induction n with
  | zero => simp [perturbationBudget]
  | succ n ih =>
    have first : gain n * ((∏ i ∈ Ico 0 n, gain i) * initial) =
        (∏ i ∈ Ico 0 (n + 1), gain i) * initial := by
      rw [prod_Ico_succ_top (Nat.zero_le n)]
      ac_rfl
    have later : gain n * (∑ j ∈ range n, (∏ i ∈ Ico (j + 1) n, gain i) * defect j) =
        ∑ j ∈ range n, (∏ i ∈ Ico (j + 1) (n + 1), gain i) * defect j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hj))]
      ac_rfl
    rw [perturbationBudget, ih, mul_add, first, later, sum_range_succ]
    simp [add_assoc]

/-- A zero gain removes all contributions from earlier steps, regardless of earlier defects. -/
theorem perturbationBudget_reset (gain defect : ℕ → NNReal) (initial : NNReal) (k : ℕ)
    (zeroGain : gain k = 0) : perturbationBudget gain defect initial (k + 1) = defect k := by
  simp [perturbationBudget, zeroGain]

/-- Compare a nominal run to an approximate run along their realized states. Only
steps strictly before the horizon need an exact update, a local gain, and a defect bound. -/
theorem nndist_le_perturbationBudget {X : Type*} [PseudoMetricSpace X]
    (step : ℕ → X → X) (run approx : ℕ → X) (gain defect : ℕ → NNReal) (horizon : ℕ)
    (exactStep : ∀ k < horizon, run (k + 1) = step k (run k))
    (localGain : ∀ k < horizon,
      nndist (step k (run k)) (step k (approx k)) ≤ gain k * nndist (run k) (approx k))
    (localDefect : ∀ k < horizon, nndist (step k (approx k)) (approx (k + 1)) ≤ defect k) :
    ∀ n ≤ horizon, nndist (run n) (approx n) ≤
      perturbationBudget gain defect (nndist (run 0) (approx 0)) n := by
  intro n hn
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have inside : n < horizon := hn
    rw [perturbationBudget]
    calc
      nndist (run (n + 1)) (approx (n + 1)) ≤
          nndist (step n (run n)) (step n (approx n)) +
            nndist (step n (approx n)) (approx (n + 1)) := by
        rw [exactStep n inside]
        exact nndist_triangle _ _ _
      _ ≤ gain n * nndist (run n) (approx n) + defect n :=
        add_le_add (localGain n inside) (localDefect n inside)
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih inside.le) zero_le) le_rfl

/-- For two input streams, the one-step defect may be bounded by changing the input
while holding the state fixed at the second run's current state. -/
theorem nndist_trajectory_le_perturbationBudget {X U : Type*} [PseudoMetricSpace X]
    (S : Cslib.FLTS X U) (x y : X) (input other : ℕ → U) (gain defect : ℕ → NNReal)
    (horizon : ℕ)
    (localGain : ∀ k < horizon,
      let a := trajectory S x input k
      let b := trajectory S y other k
      nndist (S.tr a (input k)) (S.tr b (input k)) ≤ gain k * nndist a b)
    (inputDefect : ∀ k < horizon,
      let b := trajectory S y other k
      nndist (S.tr b (input k)) (S.tr b (other k)) ≤ defect k) :
    ∀ n ≤ horizon, nndist (trajectory S x input n) (trajectory S y other n) ≤
      perturbationBudget gain defect (nndist x y) n := by
  have bound := nndist_le_perturbationBudget (fun k a => S.tr a (input k))
    (trajectory S x input) (trajectory S y other) gain defect horizon
    (fun k _ => trajectory_succ S x input k) localGain (fun k hk => by
      rw [trajectory_succ S y other k]
      exact inputDefect k hk)
  simpa only [trajectory_zero] using bound

end ControlTheory
