/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtractorRecycling
import Mathlib.Tactic.NormNum

open InformationTheory.ExtractorRecycling Finset
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

-- An empty fiber is represented by zero even when the seed alphabet is nonempty.
example (x : Bool) : fiberMass (fun _ : Bool ↦ false) true x = 0 := by simp [fiberMass]

-- Copying a fair input gives a uniform output marginal. After fully revealing that same bit,
-- the actual joint is diagonal whereas the independent comparison has all four atoms.
example : tvDist (seededMass (fun x (_ : Unit) ↦ (x, x)) (fun _ : Bool ↦ 1 / 2))
    (seededMass (fun x (w : Bool) ↦ (x, w)) (fun _ : Bool ↦ 1 / 2)) = 1 / 2 := by
  norm_num [tvDist_eq_sum_abs_sub_div_two, seededMass, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.univ_bool, Finset.filter_insert, Finset.filter_singleton]

-- When the threshold is one, every nonempty fiber is good; there is no leakage penalty even
-- if the number of named labels is very large or most labels are not attained.
example {A Z B V : Type} [Fintype A] [Fintype Z] [Fintype B] [Fintype V]
    [Nonempty A] [Nonempty Z] [Nonempty B] [DecidableEq B] [DecidableEq V] (f : A → V)
    (E : A → Z → B) {η : ℝ} (hη : 0 ≤ η) (h : Extracts E 1 η) :
    tvDist (seededMass (fun x z ↦ (f x, E x z)) (fun _ ↦ 1 / (Fintype.card A : ℝ)))
      (seededMass (fun x (w : B) ↦ (f x, w)) (fun _ ↦ 1 / (Fintype.card A : ℝ))) ≤ η := by
  simpa using recycling_bound f E (by norm_num : (0 : ℝ) < 1) hη h
