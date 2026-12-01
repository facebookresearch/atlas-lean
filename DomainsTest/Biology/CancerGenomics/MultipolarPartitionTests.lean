/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MultipolarPartition

/-! # Tests for distinct-pole chromosome partition -/

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.MultipolarPartition

-- Independent enumeration: all nine ordered allocations of two homologs to three poles.
-- Rows list all valid pairs, not the probabilities asserted by the model.
private def placements : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

example : polePairs 3 = placements := by decide

example : (polePairs 1).card = 0 := by decide

example : ((placements ×ˢ placements).filter fun ab => 2 ∉ ab.1 ∧ 2 ∉ ab.2).card = 1 := by decide

example : ((placements ×ˢ placements).filter fun ab => (2 ∈ ab.1) ≠ (2 ∈ ab.2)).card = 4 := by
  decide

-- Reusing the same random placement for both homologs has the right marginal,
-- but a different zero-hit frequency and no one-hit outcomes.
example : 3 * (placements.filter fun s => 2 ∉ s).card ≠
    ((placements ×ˢ placements).filter fun ab => 2 ∉ ab.1 ∧ 2 ∉ ab.2).card := by decide

example : ∀ s ∈ placements, ∃ d : Fin 3, d ∉ s := by decide

example : (rowMeasure 3 2).real {x | hitCount 2 x = 0} = 1 / 9 := by
  rw [nullisomy_probability (by decide)]
  norm_num

example : (rowMeasure 3 2).real {x | hitCount 2 x = 1} = 4 / 9 := by
  rw [monosomy_probability (by decide) (by decide)]
  norm_num

-- Distinct poles force a hit at each daughter when p = 2. For one homolog the
-- zero exponent in the monosomy mass must evaluate to one, not zero.
example : (rowMeasure 2 1).real {x | hitCount 0 x = 1} = 1 := by
  rw [monosomy_probability (by decide) (by decide)]
  norm_num

example : (rowMeasure 2 2).real {x | hitCount 1 x = 1} = 0 := by
  rw [monosomy_probability (by decide) (by decide)]
  norm_num

example : (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {0, 1} x} = 15 / 16 := by
  rw [atLeastOne_probability (by decide), typeChance_nullisomy_or_monosomy (by decide) (by decide)]
  norm_num

-- For two types the one-type disjoint union does not make the two at-least-once events
-- disjoint: one chromosome type can have zero hits while another has one.
example : (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {0, 1} x} ≠
    (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {0} x} +
      (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {1} x} := by
  simp only [atLeastOne_probability (p := 4) (by decide), typeChance_nullisomy,
    typeChance_monosomy (p := 4) (k := 2) (by decide) (by decide),
    typeChance_nullisomy_or_monosomy (p := 4) (k := 2) (by decide) (by decide)]
  norm_num

example : (allocationMeasure 3 2 0).real {x | 1 ≤ affectedCount 0 {1} x} = 0 := by
  rw [atLeastOne_probability (by decide)]
  norm_num
