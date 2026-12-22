/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WeightedCountLayerInsertion
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (pos : ∀ i,0<w i)
    (k : ℕ) (small : k<Fintype.card I) (H : Finset I) :
    let E := fun n => (∑ s∈(univ : Finset I).powersetCard n,
      (∏ i∈s,w i)*(if H⊆s then (1:ℝ) else 0))/(∑ s∈(univ : Finset I).powersetCard n,∏ i∈s,w i)
    E k≤E (k+1) := by
  intro E; apply (weighted_count_layer_insertion w pos k small).2 (fun s => if H⊆s then 1 else 0)
  intro s t sub; by_cases a : H⊆s
  · simp [a,a.trans sub]
  · simp [a]; split <;> norm_num
