/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedTargetBitSymmetrySwitch
import Mathlib.Tactic

open InformationTheory Set

-- At target mass 1/3 an encoder attaining the normalized ceiling one must
-- move the two targets' positive-bit rates to opposite sides of the mean.
example (a b c : ℝ) (ai : a∈Icc (0:ℝ) 1) (bi : b∈Icc (0:ℝ) 1) (ci : c∈Icc (0:ℝ) 1) :
    let r := (1/3)*(a+b)+(1-2*(1/3))*c
    r∈Ioo (0:ℝ) 1 → (min |a-r| |b-r|)^2/(r*(1-r))=1 → (a-r)*(b-r)<0 := by
  intro r ri h
  have e := (paired_target_bit_symmetry_switch (1/3) (by norm_num) (by norm_num)).2 a b c
    ⟨ai,bi,ci,ri⟩ (by convert h using 1; norm_num) (by norm_num)
  apply lt_of_not_ge; intro nonneg; have z := e.mp nonneg; norm_num at z
