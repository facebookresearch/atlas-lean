/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.StochasticFarrisReconstruction
import Mathlib.Tactic.NormNum

open Domains.Biology.Phylogenetics.StochasticFarris
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent.SitePatterns (RootedTriple)
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcDistance)

-- Swapping the two observed mismatch fractions changes the estimate's sign. This test
-- fails if Algorithm 2's printed but reversed ratio is used.
example : offsetFromMismatch (1 / 2) 0 = some (jcDistance (1 / 2)) := by
  norm_num [offsetFromMismatch, jcDistance, ProbabilityTheory.equalRatesDistance]

example : offsetFromMismatch (3 / 4) 0 = none := by
  norm_num [offsetFromMismatch]

-- Rank zero is clipped to the first order statistic; repeated values remain separate.
example : empiricalQuantile (Finset.univ : Finset (Fin 3)) ![1, 3, 3] 0 = some 1 := by
  have hsort : ([1, 3, 3] : List ℝ).mergeSort (fun a b => decide (a ≤ b)) = [1, 3, 3] := by
    apply List.mergeSort_eq_self (r := (· ≤ ·))
    norm_num [List.pairwise_cons]
  simp [empiricalQuantile, Fin.sort_univ, List.finRange_succ, hsort]

-- On three roots there are three unordered choices; orientations are not double-counted.
example : (rootPairs 3).card = 3 := by decide

-- A tied winner is rejected; a strict winner gives the correct rooted triplet.
example : strictWinner 3 3 0 = none := by decide
example : strictWinner 1 3 2 = some .bc := by decide

private def threeLineages : List (GeneTree 3) :=
  [(0, .leaf 0), (1, .leaf 1), (2, .leaf 2)]

-- Merging the first and last roots leaves the middle root in the forest.
example : (coalesce threeLineages (⟨0, by decide⟩, ⟨2, by decide⟩)).length = 2 := by decide

private def exampleSpecies : SpeciesPhylogeny 3 where
  tree := .node (.node (.leaf 0) (.leaf 1) 2) (.leaf 2) 0
  terminalTime := ![1, 2, 3]
  mutationRate := fun _ => 1

-- The branch and label assumptions admit this concrete non-clock species phylogeny.
example : exampleSpecies.Admissible (1 / 2) 2 (1 / 2) 4 1 3 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro s _
    norm_num [exampleSpecies]
  · norm_num [exampleSpecies, SpeciesPhylogeny.Admissible.bounded, Set.mem_Ioo]

-- Two leaf paths cross the shared internal branch; the third does not.
example : exampleSpecies.heights 0 = 3 := by
  norm_num [exampleSpecies, SpeciesPhylogeny.heights, SpeciesPhylogeny.heights.through,
    SpeciesTree.taxa]

example : exampleSpecies.heights 2 = 3 := by
  norm_num [exampleSpecies, SpeciesPhylogeny.heights, SpeciesPhylogeny.heights.through,
    SpeciesTree.taxa]

-- The true cherry is tested by a clade, not by the planar ordering of the child trees.
example : RootedTripleMatches exampleSpecies (Function.Embedding.refl (Fin 3)) .ab := by
  refine ⟨{0, 1}, ?_, by simp, by simp, ?_⟩
  · simp [exampleSpecies, SpeciesTree.clusters, SpeciesTree.taxa]
  · decide

private def emptyGroups : LocusGroups 1 := ⟨∅, ∅, ∅, ∅⟩

-- An empty reduction sample is not taken to be a correct inference.
example (data : Alignment 1 2 3) : estimatedExtensions data emptyGroups = none := by
  simp [estimatedExtensions, estimateOffset, empiricalQuantile, emptyGroups]
