/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseRandomGraphColoringBound
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Finset (Fin 6) → Set Ω)
    (ind : iIndepSet A μ) (mass : ∀ e, e.card=2 → μ.real (A e)=1/2) :
    let bad := fun c : Fin 6 → Fin 3 =>
      univ.biUnion fun i => (univ.filter fun j => c j=i).powersetCard 2
    μ.real (⋃ c, ⋂ e∈bad c, A e) ≤ Real.exp (6*Real.log 3-3/2) := by
  have h := (sparse_random_graph_coloring_bound 6 μ A ind (1/2) (by norm_num)
    (fun e he => by norm_num; simpa using mass e he)).1
  convert h using 2; norm_num
