/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HiddenSupportVariationRisk
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators
open MathlibExt.Probability.MarkovMixing (tvDist)

example :
    let C := (univ : Finset (Fin 4)).powersetCard 1
    let law := fun (T : Finset (Fin 4)) =>
      Sum.elim (fun _ : Fin 1 => (1 / 2 : ℝ))
        (fun j : Fin 4 => if j ∈ T then (1 / 2 : ℝ) else 0)
    let pred := Sum.elim (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 4 => 1 / 8)
    let R := fun q : Fin 1 ⊕ Fin 4 → ℝ => (∑ T ∈ C, tvDist (law T) q) / C.card
    R pred = 3 / 8 ∧ R (fun _ => 1 / 5) = 3 / 5 := by
  classical
  intro C law pred R
  have h := InformationTheory.hidden_support_variation_risk 1 4 1 (by decide) (by decide)
  let q := fun _ : Fin 1 ⊕ Fin 4 => (1 / 5 : ℝ)
  have hq (i) : 0 ≤ q i := by norm_num [q]
  have hsum : (∑ i, q i) = 1 := by
    norm_num [q, Fintype.sum_sum_type]
  have hopt := h.2.2.1
  have hflat := (h.2.2.2 q hq hsum).1
  constructor
  · convert hopt using 1 <;> norm_num [R, pred, law, C]
  · convert hflat using 1 <;> norm_num [R, q, law, C, Fintype.sum_sum_type]
