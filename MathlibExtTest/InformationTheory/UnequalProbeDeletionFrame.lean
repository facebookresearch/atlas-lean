/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnequalProbeDeletionFrame
import Mathlib.Tactic

open InformationTheory Set

-- Squared gains 3/2, 2 and 7/2 give floor one; the required magnitudes are not equal.
example : let X := fun d t : ℝ => 1-t/d
    let ok := fun t u v w : ℝ => 1+2*u*v*w=u^2+v^2+w^2 ∧
      u^2≤X (3/2) t*X 2 t ∧ v^2≤X 2 t*X (7/2) t ∧ w^2≤X (7/2) t*X (3/2) t
    IsGreatest {s∈Icc (0:ℝ) (3/2) | ∃ u v w,ok s u v w} 1 := by
  intro X ok
  obtain ⟨t,ti,root,best,_⟩ := unequal_probe_deletion_frame (3/2) 2 (7/2)
    (by norm_num) (by norm_num) (by norm_num)
  have z : (t-1)*(-4*t^2+38*t-84)=0 := by linear_combination 21*root
  have nz : -4*t^2+38*t-84≠0 := by nlinarith only [ti.2,sq_nonneg t]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nz); rwa [eq] at best
