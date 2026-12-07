/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Immunology.AntibodyEscapeScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the escape score of a variant

* A variant at `20` times its reference frequency has raw escape ratio `20`, and escape score
  `1/2` at `F = 1/40`.
* The same variant has escape score `1` at `F = 1`, and a variant absent from the selected
  sample has escape score `0`.
* A residue with two mutations has site escape score their sum.
* With four residues of site escape scores `1/100`, `1/100`, `1/100` and `3/100`, whose median
  is `1/100`, the last residue is retained and the first is not, although both have site escape
  score at least `1/100`.
-/

namespace DomainsTest.Biology.Immunology.AntibodyEscapeScore

open Finset
open Domains.Biology.Immunology.AntibodyEscapeScore

example : rawEscapeRatio 10 100 5 1000 = 20 := by
  norm_num [rawEscapeRatio]

example : escapeScore (1 / 40) 10 100 5 1000 = 1 / 2 := by
  norm_num [escapeScore, rawEscapeRatio]

example : escapeScore 1 10 100 5 1000 = 1 := by
  norm_num [escapeScore, rawEscapeRatio]

example : escapeScore (1 / 40) 0 100 5 1000 = 0 := by
  norm_num [escapeScore, rawEscapeRatio]

example : siteEscapeScore (fun _ : Unit => ({0, 1} : Finset (Fin 2))) ![1 / 5, 2 / 5] () =
    1 / 5 + 2 / 5 := by
  norm_num [siteEscapeScore]

-- The median of `![1/100, 1/100, 1/100, 3/100]` is `1/100`, so the filter asks for `3/100`.
private theorem median_sites :
    Multiset.midpointMedian (univ.val.map ![1 / 100, 1 / 100, 1 / 100, (3 : ℝ) / 100]) =
      1 / 100 := by
  rw [Multiset.midpointMedian_eq_sorted, Fin.univ_val_map, Multiset.coe_sort]
  let xs : List ℝ := [1 / 100, 1 / 100, 1 / 100, 3 / 100]
  have hs : xs.Pairwise (· ≤ ·) := by norm_num [xs, List.pairwise_cons]
  have he : (List.ofFn (![1 / 100, 1 / 100, 1 / 100, (3 : ℝ) / 100])).mergeSort
      (fun a b ↦ decide (a ≤ b)) = xs := List.mergeSort_eq_self (· ≤ ·) hs
  rw [he]
  norm_num [xs]

example : IsRetainedSite ![1 / 100, 1 / 100, 1 / 100, (3 : ℝ) / 100] 3 ∧
    ¬ IsRetainedSite ![1 / 100, 1 / 100, 1 / 100, (3 : ℝ) / 100] 0 := by
  constructor
  · exact ⟨by norm_num, by rw [median_sites]; norm_num⟩
  · rintro ⟨-, h⟩
    rw [median_sites] at h
    norm_num at h

end DomainsTest.Biology.Immunology.AntibodyEscapeScore
