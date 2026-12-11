/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MLSupertreeConvergence
import Mathlib.Tactic.FinCases

/-! # Boundary tests for the quartet and tripod experiments

Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Assumptions 2.1–2.3, Lemma 3.1. -/

open Phylogenetics.Supertree MeasureTheory

-- Both observed pairs occur and together exhaust the leaf set. There is no hidden fourth leaf.
example : alternatingPairs 0 ∪ alternatingPairs 1 = Finset.univ := by decide

-- The omitted pair, in contrast to the two observed ones, separates the parameters.
example (j : edgeSet ({0, 2} : Finset (Fin 3))) :
    lengthOn (tripod false) {0, 2} j = 2 ∧ lengthOn (tripod true) {0, 2} j = 4 := by
  have h : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  norm_num [lengthOn, h, tripod, Finset.sum_insert]

-- The two generating trees are in the resolved interior, not on a collapsed face.
example (b : Bool) (j : Fin 3) : 0 < (tripod b).val j := by
  cases b <;> fin_cases j <;> norm_num [tripod]

-- An empty or singleton leaf set has no branch to observe.
example : edgeSet ∅ = ∅ ∧ edgeSet {1} = ∅ := by decide

-- Arbitrarily strong quartet counting guarantees still hold on three leaves.
example : QuartetCoverage alternatingPairs 1 1 1 := quartetCoverage_three _ _ _ _

-- The smallest admissible four-leaf schedule cannot omit its sole quartet.
example : ¬ QuartetCoverage (fun _ => ({0, 1, 2} : Finset (Fin 4))) 1 1 1 := by
  intro h
  have hb := h 1 le_rfl Finset.univ (by decide)
  have hz : coverCount (fun _ => ({0, 1, 2} : Finset (Fin 4))) 1 Finset.univ = 0 := by decide
  norm_num [hz] at hb

-- The lower bound is for actual measure KL and applies also at the parameter endpoints.
example : ENNReal.ofReal (16 / 128) ≤ InformationTheory.klDiv (edgeLaw 0) (edgeLaw 4) := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (edgeLaw_kl (s := 0) (t := 4) ?_ ?_) <;>
    norm_num [Set.mem_Icc]

-- Product observations at zero loci and at positive sample sizes are both probability laws.
example (k : ℕ) (b : Bool) : IsProbabilityMeasure (sampleLaw (tripod b) k) := by
  let _ (i : Fin k) : IsProbabilityMeasure (restrictionLaw (tripod b) (alternatingPairs i)) :=
    (restrictionLaw_density _ _).1
  unfold sampleLaw
  infer_instance
