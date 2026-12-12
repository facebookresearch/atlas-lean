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
  norm_num [lagFactor, SparsePredecessor, edgeCount, twoEdges, Finset.card_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two]

-- A finite truncation factor does not impose a hard zero: in this valid second-lag block,
-- the nonzero coefficient 150 has objective 17500, strictly below the null objective 40000.
example : blockObjective panel 0 1 (1 / 2) 100 (fun _ => 1) emptyState 1 (fun _ => 150) <
    blockObjective panel 0 1 (1 / 2) 100 (fun _ => 1) emptyState 1 (fun _ => 0) := by
  norm_num [blockObjective, panel, Panel.response, Panel.design,
    Cslib.MachineLearning.LeastSquares.rss,
    emptyState, Matrix.mulVec, dotProduct, WeightedLasso.penalty, Fin.sum_univ_one,
    sparseFactor, lagFactor, SparsePredecessor, edgeCount, Fin.last]

-- Sign does not affect a pilot weight, and the weight never discounts a large coefficient.
example : adaptiveWeight (-(1 / 4)) = 4 ∧ adaptiveWeight 5 = 1 := by
  norm_num [adaptiveWeight]

end TruncatingGrangerTest
