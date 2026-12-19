/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AdmixedPartialPGS
import Mathlib.Tactic.NormNum

/-!
# Tests for partial and total polygenic scores in admixed cohorts
-/

open Domains.Biology.StatisticalGenetics.AdmixedPartialPGS

-- The ancestry expectation has mean `ā`.
example : bexp (1 / 4) (fun a => a) = 1 / 4 := by unfold bexp; norm_num

-- With `ā = 1/4`, `β^Eur = 2`, `β^Afr = 5`: the local partial moment is `(3/4)·4 = 3`, while the
-- local total moment is `3 + (1/4)·10 = 11/2`; dropping the `(1 − a)` factor would conflate them.
example : bexp (1 / 4) (fun a => (1 - a) * 2 * ((1 - a) * 2 + a * 5)) = 3 := by
  rw [localPar_moment]; norm_num

example : bexp (1 / 4) (fun a => 2 * ((1 - a) * 2 + a * 5)) = 11 / 2 := by
  rw [localTot_moment]; norm_num

-- The frozen-ancestry global partial moment at the same values is `(3/4)·2·(3/2 + 5/4) = 33/8`,
-- distinct from both local moments, and the partial score's own second moment is `3`.
example : bexp (1 / 4) (fun a => (1 - a) * 2 * ((1 - 1 / 4) * 2 + 1 / 4 * 5)) = 33 / 8 := by
  rw [globalPar_moment]; norm_num

example : bexp (1 / 4) (fun a => ((1 - a) * 2) ^ 2) = 3 := by
  rw [partial_variance_moment]; norm_num

-- Leading terms at `p = 10`, `v = 1/4`, `r² = 1/2`, `ā = 1/2`, `ρ = 1/5`:
-- total `9/50`, partial global `9/100`, partial local `1/4`.
example : cor2 (2 * (1 / 4) * 10 * ((1 - 1 / 2) * sigma2 (1 / 2) 10 (1 / 4) +
      1 / 2 * (1 / 5 * sigma2 (1 / 2) 10 (1 / 4))))
      (2 * (1 / 4) * 10 * sigma2 (1 / 2) 10 (1 / 4)) 1 = 9 / 50 := by
  rw [tot_eq (by norm_num) (by norm_num)]; norm_num

example : cor2 (2 * (1 / 4) * 10 * ((1 - 1 / 2) * ((1 - 1 / 2) * sigma2 (1 / 2) 10 (1 / 4) +
      1 / 2 * (1 / 5 * sigma2 (1 / 2) 10 (1 / 4)))))
      (2 * (1 / 4) * 10 * ((1 - 1 / 2) * sigma2 (1 / 2) 10 (1 / 4))) 1 = 9 / 100 := by
  rw [parGlo_eq (by norm_num) (by norm_num)]; norm_num

example : cor2 (2 * (1 / 4) * 10 * ((1 - 1 / 2) * sigma2 (1 / 2) 10 (1 / 4)))
      (2 * (1 / 4) * 10 * ((1 - 1 / 2) * sigma2 (1 / 2) 10 (1 / 4))) 1 = 1 / 4 := by
  rw [parLoc_eq (by norm_num) (by norm_num)]; norm_num

-- At `ā = 1` the partial score is constant; the totalized local partial term is `0`.
example : cor2 (2 * (1 / 4) * 10 * ((1 - 1) * sigma2 (1 / 2) 10 (1 / 4)))
      (2 * (1 / 4) * 10 * ((1 - 1) * sigma2 (1 / 2) 10 (1 / 4))) 1 = 0 := by
  rw [parLoc_eq (by norm_num) (by norm_num)]; norm_num

-- The separation at `ā = 1/2`, `ρ = 1/5`: `9/100 < 1/4`.
example : (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - 1 / 2 + 1 / 5 * (1 / 2)) ^ 2 < 1 / 2 * (1 - 1 / 2) :=
  parGlo_lt_parLoc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The global partial term also vanishes at `ā = 1` (the polynomial extension; the partial score is
-- constant there).
example : cor2 (2 * (1 / 4) * 10 * ((1 - 1) * ((1 - 1) * sigma2 (1 / 2) 10 (1 / 4) +
      1 * (1 / 5 * sigma2 (1 / 2) 10 (1 / 4)))))
      (2 * (1 / 4) * 10 * ((1 - 1) * sigma2 (1 / 2) 10 (1 / 4))) 1 = 0 := by
  rw [parGlo_eq (by norm_num) (by norm_num)]; norm_num
