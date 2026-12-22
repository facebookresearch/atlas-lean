/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ClockSkewCommonShockCells
import Mathlib.Tactic

open InformationTheory Set

-- With log contrasts 2, 1 and 3, arbitrarily high intensities fit: the exact
-- lower bound is four, independently of the nuisance row and column profiles.
example (r : ℝ) (A B : ℝ → ℝ) : let L := fun d s i j : ℝ => A i+B j-r*max i (d+s*j)
    let C := fun d s i j : ℝ => L d s (i+1) (j+1)-L d s (i+1) j-L d s i (j+1)+L d s i j
    (∃ d s : ℝ,0<r ∧ d∈Ioo (0:ℝ) 1 ∧ 0<s ∧ d+s∈Ioo (1:ℝ) 2 ∧
      C d s 0 0=2 ∧ C d s 1 0=1 ∧ C d s 1 1=3) ↔ 4≤r := by
  intro L C
  have h := clock_skew_common_shock_cells 2 1 3 r (by norm_num) (by norm_num) (by norm_num) A B
  apply h.trans; norm_num; exact fun z => by linarith
