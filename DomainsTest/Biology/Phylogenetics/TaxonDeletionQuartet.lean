/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.TaxonDeletionQuartet
import Batteries.Tactic.Lint

/-! # Tests for the fixed-split deletion rule -/

open Domains.Biology.Phylogenetics.TaxonDeletionQuartet
open Domains.Biology.PopulationGenetics.TaxonDeletion
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

example : retainSplit01.prob (balancedTree 0 1 2 3) Finset.univ = 1 := by
  simp [retainSplit01, show DisplaysSplit 0 1 (balancedTree 0 1 2 3) by decide]

example : retainSplit01.prob (balancedTree 0 2 1 3) ∅ = 1 := by
  simp [retainSplit01, show ¬ DisplaysSplit 0 1 (balancedTree 0 2 1 3) by decide]

example : obsProb (balanced (Real.log 2) (Real.log 2)) retainSplit01 ≠
    obsProb discordantQuartet retainSplit01 := by
  intro h
  have he := congrFun h ∅
  rw [fixedSplit_distinguishes_quartets.2.2.2.1, fixedSplit_distinguishes_quartets.2.2.2.2] at he
  norm_num at he

#print axioms fixedSplit_distinguishes_quartets
#print axioms exists_deletion_not_isConsistent

#lint only unusedArguments in Domains.Biology.Phylogenetics.TaxonDeletionQuartet
