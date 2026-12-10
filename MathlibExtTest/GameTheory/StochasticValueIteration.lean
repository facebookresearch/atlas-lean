/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StochasticValueIteration
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

open MathlibExt.GameTheory.StochasticValue
open MathlibExt.GameTheory.ZeroSumLP Convexity Matrix

-- A two-state game. The payoff when staying at the first state is determined by a
-- genuine mixed saddle: both players can hide a binary choice with equal probabilities.
private def gain (s : Bool) (i j : Fin 2) : ℝ :=
  if s then 3 else if i = j then 2 else 0

private noncomputable def go (s : Bool) (_ _ : Fin 2) (t : Bool) : ℝ :=
  if t = !s then 1/2 else 0

private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1/2) (by intro; norm_num) (by norm_num [Fin.sum_univ_two])

-- From false, each player can secure 1 in the immediate matrix; a terminal bonus of 8
-- in the other state adds exactly 4. This also checks stage/continuation indexing.
example : update gain go (fun s => if s then 8 else -4) false = 5 := by
  apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
  · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, gain, go, half, Fin.sum_univ_two,
      Fintype.sum_bool]
  · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, gain, go, half, Fin.sum_univ_two,
      Fintype.sum_bool]

-- The stationary pair exists even for opponents using the entire past play history.
example : ∃ (v : Bool → ℝ) (x y : Bool → StdSimplex ℝ (Fin 2)),
    update gain go v = v ∧
    (∀ Y h s, ∃ r, Filter.Tendsto (fun k => truncated gain go (fun _ => x) Y k h s)
      Filter.atTop (nhds r) ∧ v s ≤ r) ∧
    ∀ X h s, ∃ r, Filter.Tendsto (fun k => truncated gain go X (fun _ => y) k h s)
      Filter.atTop (nhds r) ∧ r ≤ v s := by
  exact stationary_saddle (q := 1/2) (fun _ => by decide) (fun _ => by decide) gain go
    (by norm_num) (fun s i j t => by unfold go; split <;> norm_num)
    (fun s i j => by cases s <;> norm_num [go, Fintype.sum_bool])

-- After two rounds starting in true, the pure strategies matching at both states pay
-- 3 immediately and 2 times the continuation probability of one half.
example : truncated gain go (fun _ _ => StdSimplex.single 0) (fun _ _ => StdSimplex.single 0)
    2 [] true = 4 := by
  norm_num [truncated, gain, go, Fin.sum_univ_two, Fintype.sum_bool, StdSimplex.weights_single,
    Finsupp.single_apply]
