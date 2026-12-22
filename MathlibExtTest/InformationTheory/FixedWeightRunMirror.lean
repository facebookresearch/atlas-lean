/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedWeightRunMirror
import Mathlib.Tactic

open InformationTheory

-- At length eight, three ones and six ones have exactly the same run law.
-- The common mean number of runs is 9/4.
example : let P := fun (a b j : ℕ) => (a.choose j:ℝ)*((b+1).choose (j+1):ℝ)/
      ((a+b+1).choose b:ℝ)
    (∀ j,P 2 5 j=P 5 2 j) ∧ (∑ j ∈ Finset.range 8,(j+1:ℝ)*P 2 5 j)=9/4 := by
  intro P
  have h := fixed_weight_run_mirror 2 5
  have e := h.2.2 5 2 (by decide)
  exact ⟨e.1.mpr (e.2.mpr (Or.inr ⟨rfl,rfl⟩)),by convert h.2.1 using 1; norm_num⟩
