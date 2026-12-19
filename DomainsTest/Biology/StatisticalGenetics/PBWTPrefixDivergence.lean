/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PBWTPrefixDivergence

/-! # PBWT examples with stable ties, interior divergence maxima, and repeated donors -/

open Domains.Biology.StatisticalGenetics.PBWT

-- The haplotypes (in chronological order) are 00, 10, 01, 00. At the second
-- boundary rows zero and one are duplicates; the two new-allele buckets are unequal.
private def panel : List (Fin 4 → Bool) := [fun h => h == 1, fun h => h == 2]

example : prefixRows panel = [0, 3, 1, 2] := by decide
example : prefixRows ([] : List (Fin 0 → Bool)) = [] := by decide
example : (prefixArray panel).symm 3 = 1 := by decide
example : divergence panel 1 = 0 ∧ divergence panel 2 = 1 ∧ divergence panel 3 = 2 := by decide
example : matchStart panel (prefixArray panel 0) (prefixArray panel 2) = 1 := by decide

-- The maximum is strictly inside (0,3], not the divergence at either outer edge.
private def splitPanel : List (Fin 4 → Bool) := [fun _ => false, fun h => decide (2 ≤ h.val)]

example : divergence splitPanel 1 = 0 ∧ divergence splitPanel 2 = 2 ∧
    divergence splitPanel 3 = 0 ∧ matchStart splitPanel 0 3 = 2 := by decide
example : matchStart panel 0 2 = 2 ∧ matchStart panel 0 3 = 0 := by decide
example : matchStart ([] : List (Fin 4 → Bool)) 0 1 = 0 := by decide
-- Unfold the two-element sorting law rather than relying on reduction through merge sort.
private theorem forwardPool : ((List.finRange 4).erase 0).erase 2 = [1, 3] := by decide
private theorem backwardPool : ((List.finRange 4).erase 2).erase 0 = [1, 3] := by decide

example : longMatchDonors panel 0 2 1 = {3} := by
  simp only [longMatchDonors, donorOrder, forwardPool, List.mergeSort_pair]
  decide

example : longMatchDonors panel 0 2 7 = {1, 3} := by
  simp only [longMatchDonors, donorOrder, forwardPool, List.mergeSort_pair]
  decide

example : conditioningSet panel {1} 0 2 1 = {3} := by
  simp only [conditioningSet, Finset.singleton_biUnion, longMatchDonors, donorOrder, forwardPool,
    backwardPool, List.mergeSort_pair]
  decide

example : conditioningSet panel {1, 2} 0 2 1 = {1, 3} := by
  simp only [conditioningSet, Finset.biUnion_insert, Finset.singleton_biUnion, longMatchDonors,
    donorOrder, forwardPool, backwardPool, List.mergeSort_pair]
  decide
example : conditioningSet panel ∅ 0 2 7 = ∅ := by decide
example : conditioningSet panel {0, 1, 2} 0 2 0 = ∅ := by decide
