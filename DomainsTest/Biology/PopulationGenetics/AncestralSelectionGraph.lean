/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AncestralSelectionGraph

/-!
# Tests for the ancestral selection graph

Branching and coalescence on a two-line sample, a stale event, the line count at the start,
the total rate with two lines, and the frozen single line.
-/

public section

namespace DomainsTest.Biology.AncestralSelectionGraph

open scoped NNReal
open Domains.Biology.PopulationGenetics.AncestralSelectionGraph

/-- Branching line `0` of a two-line sample gives fresh lines `2` and `3`. -/
example : (asgUpdate (asgInitial 2) (.branch 0)).active = {1, 2, 3} ∧
    (asgUpdate (asgInitial 2) (.branch 0)).nextFresh = 4 := by
  refine ⟨?_, by simp [asgUpdate, asgInitial]⟩
  ext x
  simp only [asgUpdate, asgInitial, Finset.mem_range, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_singleton, show (0 : ℕ) < 2 by norm_num, if_true]
  omega

/-- Coalescing lines `0` and `1` of a two-line sample gives the fresh parent line `2`. -/
example : (asgUpdate (asgInitial 2) (.coalesce 0 1)).active = {2} ∧
    (asgUpdate (asgInitial 2) (.coalesce 0 1)).nextFresh = 3 := by
  refine ⟨?_, by simp [asgUpdate, asgInitial]⟩
  ext x
  simp only [asgUpdate, asgInitial, Finset.mem_range, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_singleton]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
    omega
  · exact absurd ⟨by norm_num, by norm_num, by norm_num⟩ h

/-- An event that addresses an absent line leaves the state unchanged. -/
example : asgUpdate (asgInitial 2) (.branch 5) = asgInitial 2 := by
  simp [asgUpdate, asgInitial]

/-- Mutation marks leave the state unchanged. -/
example : asgUpdate (asgInitial 2) (.mutation 1 0) = asgInitial 2 := rfl

/-- Every stream starts with one line per sampled individual. -/
example (n : ℕ) (g : ASGStream) : asgLineCount n g 0 = n := by
  simp [asgLineCount, asgStateAfter, asgInitial]

/-- With two lines, the total rate is `2σ + 1 + 2ϑ`. -/
example (σ ϑ : ℝ≥0) : asgTotalRate σ ϑ 2 = 2 * σ + 1 + 2 * ϑ := by
  norm_num [asgTotalRate]

/-- A single line without selection or mutation is frozen. -/
example : asgFrozen 0 0 (asgInitial 1) := by
  simp [asgFrozen, asgTotalRate, asgInitial]

end DomainsTest.Biology.AncestralSelectionGraph
