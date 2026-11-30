/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StackelbergCommitment
import MathlibExt.Analysis.Convex.StdSimplexWeights

open MathlibExt.GameTheory Convexity LemkeHowsonWanted

/-- The expected payoff against a pure column is the weighted column sum. -/
theorem bilinPayoff_single_right' {M N : Type*} [Fintype M] [Fintype N]
    (C : M → N → ℝ) (x : StdSimplex ℝ M) (j : N) :
    bilinPayoff C x (StdSimplex.single j) = ∑ i, x.weights i * C i j := by
  classical
  rw [bilinPayoff_eq_right]
  simp only [StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The leader's payoff matrix in Conitzer and Sandholm's example: `!![2, 4; 1, 3]`. -/
noncomputable def leaderA : Fin 2 → Fin 2 → ℝ :=
  fun i j => (![![2, 4], ![1, 3]] i : Fin 2 → ℝ) j

/-- The follower's payoff matrix in Conitzer and Sandholm's example: `!![1, 0; 0, 1]`. -/
noncomputable def followerB : Fin 2 → Fin 2 → ℝ :=
  fun i j => (![![1, 0], ![0, 1]] i : Fin 2 → ℝ) j

theorem leaderA_apply (i j : Fin 2) : leaderA i j = (![![2, 4], ![1, 3]] i : Fin 2 → ℝ) j := rfl

theorem followerB_apply (i j : Fin 2) : followerB i j = (![![1, 0], ![0, 1]] i : Fin 2 → ℝ) j :=
  rfl

/-- The half mixture, the optimal commitment in the example. -/
noncomputable def halfMix : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])

theorem halfMix_weights_apply (i : Fin 2) : halfMix.weights i = 1 / 2 :=
  StdSimplex.ofWeights_weights _ _ _ i

/-- In Conitzer and Sandholm's example the optimistic commitment value is `7 / 2`, attained at
the half mixture, where both columns are best responses and the follower takes column `1`. -/
example : IsGreatest (commitmentPayoffs leaderA followerB) (7 / 2 : ℝ) := by
  classical
  constructor
  · refine ⟨halfMix, 1, ?_, ?_⟩
    · simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j'
      fin_cases j'
      · rw [Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [halfMix_weights_apply, followerB_apply]
      · rw [Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [halfMix_weights_apply, followerB_apply]
    · rw [bilinPayoff_single_right', Fin.sum_univ_two]
      norm_num [halfMix_weights_apply, leaderA_apply]
  · rintro v ⟨x, j, hj, hv⟩
    have hsum := x.total_fin_two
    have h0 : 0 ≤ x.weights 0 := x.weights_nonneg 0
    have h1 : 0 ≤ x.weights 1 := x.weights_nonneg 1
    simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [bilinPayoff_single_right', Fin.sum_univ_two] at hv
    fin_cases j
    · have hle := hj 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
      norm_num [followerB_apply] at hle
      norm_num [leaderA_apply] at hv
      linarith
    · have hle := hj 0
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
      norm_num [followerB_apply] at hle
      norm_num [leaderA_apply] at hv
      linarith

/-- In a `1 × 1` game the only commitment payoff is the single leader payoff. -/
example (A B : Fin 1 → Fin 1 → ℝ) : commitmentPayoffs A B = {A 0 0} := by
  classical
  ext v
  constructor
  · rintro ⟨x, j, -, hv⟩
    have hj : j = 0 := Subsingleton.elim j 0
    rw [bilinPayoff_single_right'] at hv
    simp only [Set.mem_singleton_iff]
    rw [← hv]
    simp [Finset.univ_unique, hj]
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    refine ⟨StdSimplex.single 0, 0, ?_, ?_⟩
    · simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j'
      have : j' = 0 := Subsingleton.elim j' 0
      simp [this]
    · rw [bilinPayoff_single_right']
      simp [Finset.univ_unique, hv]

/-- In the constant `2 × 2` game where the leader always gets `1`, the optimistic commitment
value `1` is attained and bounds every Nash payoff (the theorem applied at a fixed type). -/
example : ∃ v, IsGreatest (commitmentPayoffs (fun _ _ => (1 : ℝ) : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0)) v ∧
    ∀ x y, IsBimatrixNash (fun _ _ => (1 : ℝ) : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0) x y →
      bilinPayoff (fun _ _ => (1 : ℝ) : Fin 2 → Fin 2 → ℝ) x y ≤ v :=
  exists_isGreatest_commitmentPayoffs_ge_nash _ _

#print axioms exists_isGreatest_commitmentPayoffs_ge_nash
