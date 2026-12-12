/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.SplitIncompatibilitySupertrees

/-! # Examples for split-incompatibility supertree distances -/

open Biology.Phylogenetics.Supertree
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

@[expose] public section

namespace Biology.Phylogenetics.SupertreeTest

-- A common orienting leaf is implicit. Two distinct inner splits restrict to the same
-- quartet split: one incompatible input split must not be counted twice.
private def full : Finset ℕ := {0, 1, 2, 3}
private def retained : Finset ℕ := {0, 1, 2}
private def supertree : Finset (Finset ℕ) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 3}, full}
private def inputTree : Finset (Finset ℕ) := {{0}, {1}, {2}, {0, 2}, retained}
private def star : Finset (Finset ℕ) := {{0}, {1}, {2}, retained}

example : prune retained supertree = {{0}, {1}, {2}, {0, 1}, retained} := by decide
example : conflictingSuper retained supertree inputTree = {{0, 1}, {0, 1, 3}} := by decide
example : conflictingInput retained supertree inputTree = {{0, 2}} := by decide
example : (prune retained supertree ∆ inputTree).card = 2 := by decide
example : (prune retained supertree ∆ star).card = 1 ∧
    conflictingInput retained supertree star = ∅ := by decide

example : IsLeast (graftDistances false full retained supertree inputTree) 3 ∧
    IsLeast (graftDistances true full retained supertree inputTree) 4 := by
  have hs : IsBinaryHierarchy full supertree := by unfold IsBinaryHierarchy; decide
  have hg : IsBinaryHierarchy retained inputTree := by unfold IsBinaryHierarchy; decide
  have h := split_incompatibility_distances hs hg (by decide)
  exact ⟨h.2.2.1, h.2.2.2⟩

-- The contracted binary optimum need not recover a majority split. Every unrooted binary
-- tree on five leaves has exactly two disjoint cherries, which determine it.
private abbrev Cherries := Finset (Finset ℕ)
private def cherryPairs : Finset Cherries :=
  let pairs := (Finset.range 5).powersetCard 2
  ((pairs ×ˢ pairs).filter fun p => Disjoint p.1 p.2).image fun p => {p.1, p.2}

private def profile : List Cherries :=
  [{{0, 1}, {2, 3}}, {{0, 1}, {2, 4}}, {{0, 1}, {3, 4}},
   {{0, 2}, {1, 3}}, {{0, 2}, {1, 3}}]
private def score (T : Cherries) : ℕ := (profile.map fun U => (T ∆ U).card).sum

example : (profile.filter fun U => ({0, 1} : Finset ℕ) ∈ U).length = 3 := by decide
example : cherryPairs.card = 15 ∧ (cherryPairs.image score).min' (by decide) = 12 ∧
    (cherryPairs.filter fun T => score T = 12) = profile.toFinset := by decide

end Biology.Phylogenetics.SupertreeTest
