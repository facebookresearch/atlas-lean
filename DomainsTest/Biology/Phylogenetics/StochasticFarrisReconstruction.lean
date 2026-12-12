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

-- On three roots there are three unordered choices; orientations are not double-counted.
example : (rootPairs 3).card = 3 := by decide

private def exampleSpecies : SpeciesPhylogeny 3 where
  tree := .node (.node (.leaf 0) (.leaf 1) 2) (.leaf 2) 0
  terminalTime := ![1, 2, 3]
  mutationRate := fun _ => 1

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
