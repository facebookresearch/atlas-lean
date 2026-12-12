/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MixtureFDivFirstVariation

open InformationTheory Filter
open scoped Topology

-- A singular two-point perturbation, with generator u−1 and singular slope one, has zero derivative.
example := mixture_fdiv_first_variation (fun i : Bool => if i then 1 else 0)
  (fun i : Bool => if i then 0 else 1) (by intro i; cases i <;> norm_num)
  (by intro i; cases i <;> norm_num) (by norm_num) (by norm_num) (fun u => u-1)
  ((hasDerivAt_id (1:ℝ)).sub_const 1) (by norm_num) 1
