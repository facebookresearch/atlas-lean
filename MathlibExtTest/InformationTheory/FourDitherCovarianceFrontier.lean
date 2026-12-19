/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourDitherCovarianceFrontier
import Mathlib.Tactic

open InformationTheory Set

-- At 5/13 no four offsets keep all covariances between −(5/13)² and 1/12.
example : let d:=fun t : ℝ=>min t (1-t)
    let C:=fun r p : ℝ=>let q:=min p (1-p); max 0 (q-r)-q^2
    ¬∃ x y z w : ℝ,0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤w ∧ x+y+z+w=1 ∧
      ∀ r∈[d x,d y,d z,d w,d (x+y),d (y+z)],∀ p∈Icc (0:ℝ) 1,
        -((5/13:ℝ)^2)≤C r p ∧ C r p≤1/4-1/6 := by
  intro d C witness
  have h:=(four_dither_covariance_frontier (5/13) (by constructor <;> norm_num)).1
    (1/6) (by constructor <;> norm_num)
  have impossible:=h.mp witness; norm_num at impossible
