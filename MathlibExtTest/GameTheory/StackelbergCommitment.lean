/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StackelbergCommitment

open MathlibExt.GameTheory Convexity LemkeHowsonWanted

/-- In the constant `2 × 2` game where the leader always gets `1` and the follower always
gets `0`, the optimistic commitment value `1` is attained and bounds every Nash payoff. -/
example : ∃ v, IsGreatest (optimisticCommitmentPayoffs (fun _ _ => (1 : ℝ) : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0)) v ∧
    ∀ x y, IsBimatrixNash (fun _ _ => (1 : ℝ) : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0) x y →
      bilinPayoff (fun _ _ => (1 : ℝ) : Fin 2 → Fin 2 → ℝ) x y ≤ v :=
  exists_isGreatest_optimisticCommitmentPayoffs_ge_nash _ _

/-- A `1 × 1` instance: the only commitment payoff is `A 0 0`. -/
example (A B : Fin 1 → Fin 1 → ℝ) :
    ∃ v, IsGreatest (optimisticCommitmentPayoffs A B) v :=
  (exists_isGreatest_optimisticCommitmentPayoffs_ge_nash A B).imp
    fun _ h => h.1

#print axioms exists_isGreatest_optimisticCommitmentPayoffs_ge_nash
