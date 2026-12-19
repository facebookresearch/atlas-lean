/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.MigrationGenerator
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Why a positive Laplace parameter is needed on an unbounded mass grid -/

open Finset Matrix Real ProbabilityTheory
open MathlibExt.Probability.MultitypeFellerDiffusion

-- Particles move from type zero to type one at rate two. Only type one is observed.
private def Q : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 2; 0, 0]
private def f : Fin 2 → ℝ := ![0, 1]
private noncomputable abbrev F := laplaceTest f

private lemma hQ : IsRateMatrix Q := by
  constructor
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [Q] at *
  · intro i; fin_cases i <;> norm_num [Q, Fin.sum_univ_two]

private noncomputable abbrev jump (N : ℕ) (x : Fin 2 → ℝ) := ∑ i, (N : ℝ) * x i *
  ((∑ j ∈ univ.erase i, Q i j *
    (F (x - Pi.single i (1 / (N : ℝ)) + Pi.single j (1 / (N : ℝ))) - F x)) +
    (N : ℝ) / 2 * (F (x + Pi.single i (1 / (N : ℝ))) - F x +
      (F (x - Pi.single i (1 / (N : ℝ))) - F x)))

private lemma axis (N : ℕ) (hN : 0 < N) (m : ℕ) :
    jump N ![(m : ℝ), 0] = m * (N : ℝ) * 2 * (exp (-1 / N) - 1) := by
  let k : Fin 2 → ℕ := ![m * N, 0]
  have hx : (fun i ↦ (k i : ℝ) / N) = ![(m : ℝ), 0] := by
    funext i; fin_cases i <;> simp [k, Nat.ne_of_gt hN]
  have h := (branching_migration_generator_limit hQ (by norm_num : (0 : ℝ) < 1) f
    (fun i ↦ by fin_cases i <;> norm_num [f])).1 N hN k
  dsimp only at h; rw [hx] at h
  simp only [mul_one, congrFun hx] at h
  change jump N ![(m : ℝ), 0] = _ at h
  rw [h]; simp [laplaceTest, dotProduct, Fin.sum_univ_two, f, Q]; ring

-- The limiting generator is -2m on the unobserved axis. For every fixed grid spacing,
-- the error grows without bound with m despite uniform convergence on each compact set.
example (N : ℕ) (hN : 0 < N) (C : ℝ) : ∃ m : ℕ,
    C < jump N ![(m : ℝ), 0] - generator (1 / 2) 0 Q F ![(m : ℝ), 0] := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh : (-1 : ℝ) / N + 1 < exp (-1 / N) := add_one_lt_exp (by positivity)
  have ha : 0 < (N : ℝ) * 2 * (exp (-1 / N) - 1) + 2 := by
    have h := mul_lt_mul_of_pos_left hh hn
    field_simp at h; rw [neg_div]; nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ((N : ℝ) * 2 * (exp (-1 / N) - 1) + 2))
  refine ⟨m, ?_⟩
  have hl : generator (1 / 2) 0 Q F ![(m : ℝ), 0] = -(m : ℝ) * 2 := by
    rw [generator_laplaceTest]; simp [branchingMechanism, laplaceTest, mulVec, dotProduct,
      Fin.sum_univ_two, f, Q]
  rw [axis N hN, hl]; linarith only [(div_lt_iff₀ ha).mp hm]
