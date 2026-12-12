/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricRunBitInformationLadder
import Mathlib.Tactic

open InformationTheory Real

-- At continuation one half, width four beats width two, but width eight loses
-- to width four: choosing the least significant bit is not always best.
example : let p := fun (k : ℕ) (t : ℝ) => (1/2:ℝ)^k*exp ((k:ℝ)*t)/
      (1+(1/2:ℝ)^k*exp ((k:ℝ)*t))
    let J := fun k : ℕ => (deriv (p k) 0)^2/(p k 0*(1-p k 0))
    J 2<J 4 ∧ J 8<J 4 := by
  intro p J
  have h := (geometric_run_bit_information_ladder (1/2) (by constructor <;> norm_num)).1
  have r (k : ℕ) (hk : 0<k) : J k=(k:ℝ)^2*(1/2:ℝ)^k/(1+(1/2:ℝ)^k)^2 := (h k hk).2.1
  rw [r 2 (by decide),r 4 (by decide),r 8 (by decide)]; norm_num
