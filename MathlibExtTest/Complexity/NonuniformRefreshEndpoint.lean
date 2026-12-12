/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NonuniformRefreshEndpoint
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1) (j : I) (least : ∀ i, p j ≤ p i) :
    let r := -p j / (1-p j)
    (∀ a b : I, 0 ≤ (if a=b then r else 0) + (1-r) * p b) ∧ r + (1-r)*p j = 0 := by
  have h := nonuniform_refresh_endpoint p hp mass j least
  intro r
  refine ⟨(h.2.2.1 r).mpr ⟨le_rfl, ?_⟩, ?_⟩
  · have pj : p j ≤ 1 := mass ▸ single_le_sum (fun i _ => (hp i).le) (mem_univ j)
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp j).le) (sub_nonneg.mpr pj)).trans
      zero_le_one
  · simpa only [ite_true] using (h.2.2.2 j).mpr rfl
