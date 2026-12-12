/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MartonCouplingDivergence

open InformationTheory

-- Disjoint point masses force unit conditional mismatch cost.
example := marton_coupling_divergence (fun b : Bool => if b then 1 else 0)
  (fun b : Bool => if b then 0 else 1) (by intro b; cases b <;> norm_num)
  (by intro b; cases b <;> norm_num) (by norm_num) (by norm_num)
