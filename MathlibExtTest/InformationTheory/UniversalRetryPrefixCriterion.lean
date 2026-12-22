/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniversalRetryPrefixCriterion
import Mathlib.Tactic

open InformationTheory

-- With both modes worse in the second class, a prior and an optimal
-- deadline exist for which neither one-step continuation stays optimal.
example : let F := fun u v : ℝ => fun i j : ℕ => u*(1/4)^i*(1/3)^j+v*(3/4)^i*(1/2)^j
    let best := fun (f : ℕ → ℕ → ℝ) i j => ∀ k l,k+l=i+j → f i j≤f k l
    ¬(∀ u>0,∀ v>0,∀ i j,best (F u v) i j → best (F u v) (i+1) j ∨ best (F u v) i (j+1)) := by
  intro F best h
  have z := (universal_retry_prefix_criterion (1/4) (1/3) (3/4) (1/2) (by norm_num)
    (by norm_num) (by norm_num)).mp h
  norm_num at z
