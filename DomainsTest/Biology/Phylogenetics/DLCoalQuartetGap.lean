/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.DLCoalQuartetGap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Boundary checks for quartet geometry and the birth–death marginals -/

open Biology.Phylogenetics.DLCoal

-- In a caterpillar the ancestor used for the sharing count is not the quartet root.
example : ancestor (ancestor [false, false, false] [false, false, true]) [false, true] = [false] ∧
    ancestor [false] [true] = [] := by decide

-- With two equally represented loci, the fixed-count collision bound is attained.
example : (∑ j : Fin 2, ((![2, 2] j : ℕ) : ℝ) ^ 2) / (∑ j : Fin 2, ((![2, 2] j : ℕ) : ℝ)) ^ 2 =
    1 / 2 := by norm_num [Fin.sum_univ_two]

-- A locus with no descendants does not count towards the sampling weights.
example : (∑ j : Fin 2, ((![0, 3] j : ℕ) : ℝ) ^ 2) / (∑ j : Fin 2, ((![0, 3] j : ℕ) : ℝ)) ^ 2 =
    1 := by norm_num [Fin.sum_univ_two]

example (m : Model) (h : m.birth = m.loss) : m.maxExpectedCopies ≤ 1 := by
  simpa [h] using maxExpectedCopies_le m
