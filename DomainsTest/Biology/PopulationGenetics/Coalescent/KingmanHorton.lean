/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton

/-! # Tests for Kingman and white-noise shapes -/

@[expose] public section

open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open MathlibExt.Combinatorics.Horton MathlibExt.Biology.PopulationGenetics.Coalescent

-- The unique one-leaf history has no fork, and order-one frequency one at every sample size.
example (h : RankedHistory 1) : kingmanShape h = leaf := rfl

example {n : ℕ} (h : RankedHistory (n + 1)) : kingmanFraction 1 h = 1 := by
  rw [kingmanFraction, branchCount_one, leafCount_kingmanShape, div_self (by positivity)]

-- Four leaves: among 18 equally likely histories, six are balanced and twelve are combs.
-- This checks which live lineages are joined, not just conservation of the number of leaves.
example : (Finset.univ.filter (fun h : RankedHistory 4 =>
    branchCount (some (kingmanShape h)) 2 = 2)).card = 6 ∧
    (Finset.univ.filter (fun h : RankedHistory 4 =>
    branchCount (some (kingmanShape h)) 2 = 1)).card = 12 := by decide +kernel

-- Empty, monotone, single-peak, and two-peak ordinary samples, including boundary peaks.
example : noiseShape ([] : List ℕ) = none := rfl
example : noiseShape [1, 2, 3] = some leaf := rfl
example : noiseShape [1, 3, 2] = some leaf := rfl
example : noiseShape [3, 1, 2] = some (fork leaf leaf) := rfl

-- The same three values produce four extended peaks but only two ordinary peaks.
example : leafCount (extendedShape [3, 1, 2]) = 4 ∧
    branchCount (noiseShape [3, 1, 2]) 1 = 2 := by decide

-- Of all six strict rank orders of three white-noise values, exactly two give a balanced tree.
example : (([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] :
    List (List ℕ)).map (fun xs => branchCount (some (extendedShape xs)) 2)) = [1, 1, 2, 1, 2, 1] :=
  by decide

#print axioms leafCount_kingmanShape
#print axioms prune_extendedShape
#print axioms leafCount_extendedShape
#print axioms pruned_law_of_sameShapeLaw
#print axioms whiteNoise_rootHorton_of_kingman
