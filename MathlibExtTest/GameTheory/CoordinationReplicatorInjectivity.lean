/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.CoordinationReplicatorInjectivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open MathlibExt.GameTheory.CoordinationReplicator

-- The exact weak-selection hypothesis in the two-locus model suffices.
example {M N : Type*} [Fintype M] [Fintype N] (B : Matrix M N ℝ) {s : ℝ} (hs : s < 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (1 - s) (1 + s)) :
    Set.InjOn (replicatorMap B) (Set.range profileVec) :=
  replicatorMap_injOn fun i j => (sub_pos.mpr hs).trans_le (hB i j).1

private def game : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 3, 4]

-- The second strategy is on the boundary and the first has an unequal mixture.
-- Weighting the first column by (1/4,3/4) gives mean 11/4, hence shares 2/11 and 9/11.
example (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (hz : z ∈ Set.range profileVec)
    (h : replicatorMap game z = (![2/11, 9/11], ![1, 0])) :
    z = (![1/4, 3/4], ![1, 0]) := by
  apply replicatorMap_injOn (B := game) (by intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [game]) hz
  · rw [mem_range_profileVec_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · rw [h]
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · fin_cases i <;> norm_num [replicatorMap, payoff, game, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · fin_cases j <;> norm_num [replicatorMap, payoff, game, Matrix.mulVec, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two]

-- Strict positivity matters even if the two profiles both have positive payoff:
-- a missing row makes the mass assigned to it invisible after normalization.
example : ¬ Set.InjOn (replicatorMap (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ))
    (Set.range profileVec) := by
  intro hinj
  have ha : (![1, 0], ![1]) ∈ Set.range (profileVec (M := Fin 2) (N := Fin 1)) := by
    rw [mem_range_profileVec_iff]
    refine ⟨?_, by norm_num [Fin.sum_univ_two], ?_, by norm_num⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i; norm_num
  have hb : (![1/2, 1/2], ![1]) ∈ Set.range (profileVec (M := Fin 2) (N := Fin 1)) := by
    rw [mem_range_profileVec_iff]
    refine ⟨?_, by norm_num [Fin.sum_univ_two], ?_, by norm_num⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i; norm_num
  have he := hinj ha hb (by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · fin_cases i <;> norm_num [replicatorMap, payoff, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j
      norm_num [replicatorMap, payoff, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two])
  have := congrFun (congrArg Prod.fst he) 0
  norm_num at this
