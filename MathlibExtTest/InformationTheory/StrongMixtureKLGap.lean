/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.StrongMixtureKLGap

open InformationTheory Real

-- Disjoint point masses mixed equally have gap at least one half nat.
example := (strong_mixture_kl_gap (fun i : Bool => if i then (1 : ℝ) else 0)
  (fun i : Bool => if i then (0 : ℝ) else 1) (fun _ => (1 : ℝ) / 2)
  (by intro i; cases i <;> norm_num) (by intro i; cases i <;> norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 2)
  (by constructor <;> norm_num)).2.2.1
