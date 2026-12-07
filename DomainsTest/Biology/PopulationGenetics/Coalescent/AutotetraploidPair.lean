/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Coalescent.AutotetraploidPair
import MathlibExt.Probability.FiniteMarkovChain
import Mathlib.Tactic.NormNum

/-! # Finite autotetraploid sampling and kernel checks -/

open Domains.Biology.PopulationGenetics.Coalescent.AutotetraploidPair
open MathlibExt.Probability.FiniteMarkovChain
open scoped ENNReal

-- Local homolog labels do not identify chromosomes from different individuals.
example : pairState (0 : Fin 2) 1 0 0 = 1 ∧ pairState (0 : Fin 2) 0 0 1 = 0 ∧
    pairState (0 : Fin 2) 0 2 2 = 2 := by decide

-- There is no within-gamete coalescence even when there is only one parent.
example : oneGamete 1 2 = 0 := by simp [PMF.pure_apply]

-- The endpoint homologs have the same marginal, despite appearing only on one side of
-- the sorted gamete pairs. A sampler that just takes the smaller homolog fails this test.
example : markedCopy 0 = 1 / 4 ∧ markedCopy 3 = 1 / 4 := by
  norm_num [markedCopy_eq_uniform, PMF.uniformFintype_apply]

-- One parent supports a within pair but no between-individual initial sample. There is also
-- no parent at all when N=0. The formal between row at N=1 does not imply sampleability.
example : IsEmpty (Fin 0) := inferInstance
example : ¬ ∃ p q : Fin 1, p ≠ q := by rw [exists_distinct_individuals_iff]; decide
example : ∃ p q : Fin 2, p ≠ q := ⟨0, 1, by decide⟩

example : (transitionMatrix 1).prob 0 = ![5 / 6, 0, 1 / 6] ∧
    (transitionMatrix 1).prob 1 = ![3 / 4, 0, 1 / 4] := by
  norm_num [transitionMatrix_prob]

-- All six transient entries at the first size where both initial groupings are attainable.
example : (transitionMatrix 2).prob 0 = ![7 / 12, 1 / 3, 1 / 12] ∧
    (transitionMatrix 2).prob 1 = ![3 / 8, 1 / 2, 1 / 8] := by
  norm_num [transitionMatrix_prob]

-- At larger N the difference persists under regrouping; reversing the order of the pair
-- itself is harmless.
example : (transitionMatrix 3).prob (pairState (0 : Fin 3) 0 1 0) 2 <
    (transitionMatrix 3).prob (pairState (1 : Fin 3) 0 1 0) 2 := by
  rw [pairState_swap (0 : Fin 3) 0 0 1, pairState_swap (0 : Fin 3) 1 0 1]
  exact coalescence_lt_of_regroup (by decide) (by decide)

-- Use the existing finite-chain kernel and compare every singleton to the original PMF.
example (N : ℕ) [NeZero N] (i j : Fin 3) :
    finiteChainKernel (transitionMatrix N) i {j} = step N i j := by
  rw [finiteChainKernel_eq_step]
  exact (step N i).toMeasure_apply_singleton j (measurableSet_singleton j)

example : finiteChainKernel (transitionMatrix 2) 2 ({2} : Finset (Fin 3)) = 1 := by
  rw [finiteChainKernel_apply]
  norm_num [transitionMatrix_prob]
