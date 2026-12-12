/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.TruncatingLassoGranger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Boundary and scale tests for the truncating lasso -/

@[expose] public section

namespace TruncatingGrangerTest

open TruncatingGranger

private def emptyState : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ => 0

private def panel : Panel 1 1 2 where
  sample_pos := by decide
  extra := 0
  data := fun time _ _ => if time.val = 2 then 200 else if time.val = 1 then 0 else 1

-- The most recent lag is unpenalized by truncation, even for the empty state.
example : lagFactor 0 (1 / 2) 100 emptyState 0 = 1 := by
  norm_num [lagFactor, SparsePredecessor]

-- The second lag is inflated. The most recent design is zero, but the oldest one is one.
private theorem sparseFactor : lagFactor 0 (1 / 2) 100 emptyState 1 = 100 := by
  norm_num [lagFactor, SparsePredecessor, edgeCount, emptyState]

-- Two edges into the second target suffice at equality, even though the first row is empty.
private def twoEdges : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ i _ => if i = 1 then 1 else 0

example : lagFactor 0 (1 / 2) 100 twoEdges 1 = 1 := by
  have hc (s : Fin 2) : edgeCount (twoEdges s) = 2 := by
    unfold edgeCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    norm_num [twoEdges]
  norm_num [lagFactor, SparsePredecessor, hc]

-- A finite truncation factor does not impose a hard zero: in this valid second-lag block,
-- the nonzero coefficient 150 has objective 17500, strictly below the null objective 40000.
example : blockObjective panel 0 1 (1 / 2) 100 (fun _ => 1) emptyState 1 (fun _ => 150) <
    blockObjective panel 0 1 (1 / 2) 100 (fun _ => 1) emptyState 1 (fun _ => 0) := by
  have hd : panel.data 0 0 0 = 1 := rfl
  norm_num [blockObjective, panel, Panel.response, Panel.design,
    Cslib.MachineLearning.LeastSquares.rss, emptyState, Matrix.mulVec, dotProduct,
    WeightedLasso.penalty, Fin.sum_univ_one, lagFactor, SparsePredecessor, edgeCount, Fin.last, hd]

-- Sign does not affect a pilot weight, and the weight never discounts a large coefficient.
example : adaptiveWeight (-(1 / 4)) = 4 ∧ adaptiveWeight 5 = 1 := by
  norm_num [adaptiveWeight]

private def shortPanel : Panel 1 1 1 where
  sample_pos := by decide
  extra := 0
  data := fun time _ _ => if time.val = 0 then 1 else 3

-- From zero, a one-lag sweep with y = 3, X = 1, λ = 2 reaches coefficient 2 and stays there.
example : IsEstimate shortPanel 2 (1 / 2) 7 (fun _ _ _ => 1) (fun _ _ _ => 0)
    (fun _ _ _ => 2) := by
  let run : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k _ _ _ => if k = 0 then 0 else 2
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, fun _ _ _ => zero_le_one,
    run, by rfl, ?_, ?_⟩
  · intro k t i
    obtain rfl : t = 0 := Subsingleton.elim _ _
    refine ⟨Set.mem_univ _, fun v _ => ?_⟩
    have h := Cslib.MachineLearning.LeastSquares.softThreshold_le (t := 1) (by norm_num) 3 (v 0)
    norm_num [Cslib.MachineLearning.LeastSquares.softThreshold] at h
    norm_num [blockObjective, run, shortPanel, Panel.response, Panel.design,
      Cslib.MachineLearning.LeastSquares.rss, WeightedLasso.penalty, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.last, lagFactor, SparsePredecessor, sq] at h ⊢
    have hd : shortPanel.data 0 0 0 = 1 := rfl
    norm_num [hd]
    exact h
  · intro t i j
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simp [run, Nat.ne_of_gt hk]

end TruncatingGrangerTest
