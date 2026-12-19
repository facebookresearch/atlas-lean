/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeSiteCurvatureAllocation
import Mathlib.Tactic

open InformationTheory

-- A site at 1/3 makes the least variance 81, and the minimizing allocation
-- is necessarily (1/3,1/2,1/6).
example (p q r : ℝ) (hp : 0<p) (hq : 0<q) (hr : 0<r) (h : p+q+r=1) :
    9/p+(81/4)/q+(9/4)/r=81 ↔ p=1/3 ∧ q=1/2 ∧ r=1/6 := by
  have e := ((three_site_curvature_allocation (1/3)
    (by constructor <;> norm_num)).2.1 p q r hp hq hr h).2.1
  norm_num at e ⊢; exact e
