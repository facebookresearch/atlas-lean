/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlatUrnPosteriorRisk
import Mathlib.Tactic

open Finset InformationTheory

-- One success, two failures and three unseen objects: forecasting two remaining
-- successes has squared risk 8/5 rather than the posterior optimum 24/25.
example : let w := fun j : ℕ => (((1+j).choose j:ℝ)*((2+(3-j)).choose (3-j):ℝ))
    let E := fun g : ℕ → ℝ => (∑ j ∈ range (3+1),w j*g j)/(∑ j ∈ range (3+1),w j)
    E (fun j => j)=6/5 ∧ E (fun j => ((j:ℝ)-2)^2)=8/5 ∧
      E (fun j => ((j:ℝ)-6/5)^2)=24/25 := by
  intro w E
  have h := flat_urn_posterior_risk 1 2 3
  have m := h.2.1; have a := h.2.2.1 2; have b := h.2.2.1 (6/5)
  change E _=_ at m a b
  exact ⟨by rw [m]; norm_num,by rw [a]; norm_num,by rw [b]; norm_num⟩
