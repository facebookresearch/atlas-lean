/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonExposureSplit
import Mathlib.Tactic

open Real InformationTheory

-- At exposures 1 and 3, observing (2,0) is six times less likely than (1,1)
-- for every positive common rate, but no constant ratio can fit (2,0) versus (0,1).
example : let m := fun (rate : ℝ) (n : ℕ) => exp (-rate) * rate^n / n.factorial
    let L := fun (r : ℝ) (u : ℕ × ℕ) => m (1*r) u.1 * m (3*r) u.2
    (∀ r : ℝ, 6*L r (2,0) = L r (1,1)) ∧
      ¬ ∃ c > (0:ℝ), ∀ r > (0:ℝ), L r (2,0) = c * L r (0,1) := by
  intro m L
  have h := poisson_exposure_split 1 3 (by norm_num) (by norm_num)
  constructor
  · intro r; have a := h.1 r 2 0; have b := h.1 r 1 1
    change L r (2,0) = m ((1+3)*r) (2+0) * _ at a
    change L r (1,1) = m ((1+3)*r) (1+1) * _ at b
    rw [a,b]; norm_num [Nat.choose]; ring
  · intro e; have bad := (h.2 (2,0) (0,1)).mp e; norm_num at bad
