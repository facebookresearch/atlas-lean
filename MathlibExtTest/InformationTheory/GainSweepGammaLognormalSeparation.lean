/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GainSweepGammaLognormalSeparation
import Mathlib.Tactic

open InformationTheory

-- Both electronics may have arbitrary third and fourth cumulants. At gain three
-- the lognormal contrast for squared coefficient of variation two exceeds that for one.
example (E : ℕ → ℝ) : let sweep := fun j (c : ℝ) => (E j+(6:ℝ)^j*c)-(E j+3^j*c)
    let L := fun z : ℝ =>
      let q := 1+z; let r := (1+z)^3; let s := (1+z)^6
      49*sweep 2 (q-1)*sweep 4 (s-4*r-3*q^2+12*q-6)/(45*(sweep 3 (r-3*q+2))^2)
    L 1<L 2 := by
  intro sweep L
  have h := (((gain_sweep_gamma_lognormal_separation 2 3 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) E E).2 2 (by norm_num)).2 1 (by norm_num)).mpr
    (by norm_num)
  simpa [L,sweep,show (2:ℝ)*3=6 by norm_num] using h
