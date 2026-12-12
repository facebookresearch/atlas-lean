/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.RandomLGTSpeciesTree
import Mathlib.Tactic.NormNum

open Finset Domains.Biology.Phylogenetics.RandomLGT
open scoped NNReal

-- No observed genes: the frequency is zero, not a uniform allocation to all resolutions.
example (g : Fin 0 → Observation) (X : Finset ℕ) (ρ : Finset (Finset ℕ)) :
    quartetFrequency g X ρ = 0 := by simp [quartetFrequency]

-- Following the younger recipient jump first moves taxon 0 onto lineage 1;
-- it then follows the older jump onto lineage 2. A cut between the jumps sees only the first.
example (a b t : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (ht : b < t) (hta : t < a) :
    ancestor 0 0 [(a, {0}, {1}), (b, {1}, {2})] = 2 ∧
      ancestor t 0 [(a, {0}, {1}), (b, {1}, {2})] = 1 := by
  simp [ancestor, ha, hb, hta, not_lt_of_ge ht.le]

-- The third gene omits taxon 3 and does not enter the denominator. One of the
-- remaining two votes for 01|23 and the other for 02|13.
private def observations : Fin 3 → Observation :=
  ![(range 4, {{0, 1}, {2, 3}}), (range 4, {{0, 2}, {1, 3}}), (range 3, {{0, 1}, {2}})]

example : quartetFrequency observations (range 4) {{0, 1}, {2, 3}} = 1 / 2 := by
  let X := range 4
  let ρ : Finset (Finset ℕ) := {{0, 1}, {2, 3}}
  let C := univ.filter fun i : Fin 3 => X ⊆ (observations i).1
  have hC : C.card = 2 := by decide
  have hW : (C.filter fun i => displays (observations i) X ρ).card = 1 := by decide
  change (((C.filter fun i => displays (observations i) X ρ).card : ℕ) : ℝ) / C.card = _
  rw [hC, hW]
  norm_num
