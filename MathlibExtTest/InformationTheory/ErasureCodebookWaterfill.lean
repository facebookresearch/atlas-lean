/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureCodebookWaterfill
import Mathlib.Tactic

open InformationTheory Finset

-- One symbol is always delivered and the other survives one quarter of the time.
-- The best sampling probabilities are 4/5 and 1/5, not a uniform pair of draws.
example : let s := fun b : Bool => if b then (1:ℝ) else 1/4
    let S := fun q : Bool → ℝ => ∑ a, ∑ b, q a*q b*(if a=b then s a else s a+s b)/2
    IsGreatest {z | ∃ q : Bool → ℝ, ((∀ i, 0 ≤ q i) ∧ (∑ i,q i)=1) ∧ S q=z} (21/40) ∧
      S (fun _ => 1/2) = 15/32 := by
  intro s S
  have h := erasure_codebook_waterfill s (by intro i; cases i <;> norm_num [s]) (1/5)
    (by norm_num [s,Fintype.sum_bool])
  have top := h.1
  constructor
  · convert top using 1; norm_num [s,S,Fintype.sum_bool]
  · norm_num [s,S,Fintype.sum_bool]
