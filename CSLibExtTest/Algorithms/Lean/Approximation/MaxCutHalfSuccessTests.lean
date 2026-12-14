/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.MaxCutHalfSuccess
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the probability of cutting half the edges
-/

namespace Cslib.Algorithms.Lean.MaxCut

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.Combinatorics.RandomSubset

-- On a single edge the bound is sharp: two of the four labelings cut the edge.
example : (fairLaw (Fin 2)).real {x | 1 ≤ 2 * cutCount (⊤ : SimpleGraph (Fin 2)) x} = 1 / 2 := by
  let good := univ.filter fun x => 1 ≤ 2 * cutCount (⊤ : SimpleGraph (Fin 2)) x
  have hcard : good.card = 2 := by decide
  have hevent : {x | 1 ≤ 2 * cutCount (⊤ : SimpleGraph (Fin 2)) x} = (good : Set _) := by
    ext x
    simp [good]
  rw [hevent, measureReal_def, fairLaw_eq_uniformOn, uniformOn_univ, Measure.count_apply_finset,
    hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

-- On six edges, a cut of exactly three edges is a success, not a failure.
example : let G := (⊤ : SimpleGraph (Fin 4))
    let x := ![true, false, false, false]
    cutCount G x = 3 ∧ G.edgeFinset.card = 2 * cutCount G x := by decide

-- The budget counts assignments, not vertex labels: one edge and k = 2 gives four assignments.
example : (3 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin 4 => fairLaw (Fin 2)).real
    {ω | ∃ i, 1 ≤ 2 * cutCount (⊤ : SimpleGraph (Fin 2)) (ω i)} := by
  have he : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have h := le_measureReal_fairRuns_exists_half_le_cutCount (⊤ : SimpleGraph (Fin 2))
    (by decide) 2
  norm_num [he] at h ⊢
  exact h

end Cslib.Algorithms.Lean.MaxCut
