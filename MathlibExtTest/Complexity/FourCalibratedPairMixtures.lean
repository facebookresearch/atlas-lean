/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourCalibratedPairMixtures
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let m := fun (p q : ℝ × ℝ) (t : ℝ) => (t*p.1+(1-t)*q.1,t*p.2+(1-t)*q.2)
    ∀ s t : ℝ,m (1/2,1/25) (1,4/25) s=m (9/10,2/25) (3/5,2/25) t ↔ s=2/3 ∧ t=2/9 := by
  intro m s t
  have h := (four_calibrated_pair_mixtures (1/10) (2/10) (4/10) (8/10)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2 s t
  norm_num [m] at h ⊢; exact h
