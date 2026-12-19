/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ClusterReplicateBudget
import Mathlib.Tactic

open InformationTheory

-- With a setup fee of six, two and three observations per cluster are both optimal.
example : let F := fun x : ℝ => (6+x)*(1+1/x)
    (∀ j : ℕ,F 2≤F (j+1:ℕ)) ∧ (∀ j : ℕ,F 3≤F (j+1:ℕ)) := by
  intro F
  have h := (cluster_replicate_budget 1 1 6 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2
  constructor
  · have aux := (h 1).2 (by norm_num)
    norm_num [F] at aux ⊢; exact aux
  · have aux := (h 2).2 (by norm_num)
    norm_num [F] at aux ⊢; exact aux
