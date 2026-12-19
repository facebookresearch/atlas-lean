/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedSignalVarianceInterval
import Mathlib.Tactic

open InformationTheory

-- For variances 4 and 9 and covariance 5, positive semidefiniteness of the
-- residual matrix permits exactly the shared variances from 0 through 11/3.
example (t : ℝ) : (0 ≤ t ∧ ∀ u v : ℝ, 0 ≤ 4*u^2+2*5*u*v+9*v^2-t*(u+v)^2) ↔
    t ∈ Set.Icc 0 (11/3 : ℝ) := by
  have h := (shared_signal_variance_interval 4 9 5 (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 t
  norm_num at h ⊢; exact h
