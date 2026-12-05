/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WalnutOeisProblemsMemGreedySubsumfreeIff

namespace MathlibExtTest.Combinatorics.Enumerative.WalnutOeisProblemsMemGreedySubsumfreeIff

open MetaMathlibExt

-- Thirteen is the largest exceptional member of S_{1,2,3}.
example : 13 ∈ greedySubsumfreeBelow 1 2 3 (13 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 13) (by decide)).1
  rw [h]
  decide

-- Thirty-seven exceeds one period and lies in S_{1,2,3} by its residue.
example : 37 ∈ greedySubsumfreeBelow 1 2 3 (37 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 37) (by decide)).1
  rw [h]
  decide

-- Thirty exceeds one period and lies outside S_{1,2,3}.
example : 30 ∉ greedySubsumfreeBelow 1 2 3 (30 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 30) (by decide)).1
  rw [h]
  decide

-- Nineteen is the largest exceptional member of S_{1,3,4}.
example : 19 ∈ greedySubsumfreeBelow 1 3 4 (19 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 19) (by decide)).2.1
  rw [h]
  decide

-- Fifty-three exceeds one period and lies in S_{1,3,4} by its residue.
example : 53 ∈ greedySubsumfreeBelow 1 3 4 (53 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 53) (by decide)).2.1
  rw [h]
  decide

-- Fifty exceeds one period and lies outside S_{1,3,4}.
example : 50 ∉ greedySubsumfreeBelow 1 3 4 (50 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 50) (by decide)).2.1
  rw [h]
  decide

-- Twenty-five is the largest exceptional member of S_{1,4,5}.
example : 25 ∈ greedySubsumfreeBelow 1 4 5 (25 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 25) (by decide)).2.2
  rw [h]
  decide

-- Sixty-nine exceeds one period and lies in S_{1,4,5} by its residue.
example : 69 ∈ greedySubsumfreeBelow 1 4 5 (69 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 69) (by decide)).2.2
  rw [h]
  decide

-- Sixty exceeds one period and lies outside S_{1,4,5}.
example : 60 ∉ greedySubsumfreeBelow 1 4 5 (60 + 1) := by
  have h := (mem_greedySubsumfree_iff (z := 60) (by decide)).2.2
  rw [h]
  decide

end MathlibExtTest.Combinatorics.Enumerative.WalnutOeisProblemsMemGreedySubsumfreeIff
