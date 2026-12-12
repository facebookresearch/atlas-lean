/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KLPearsonMixtureIntegral

open InformationTheory Finset Real

-- A nonconstant binary path in the input experiment and a singleton output path.
example := (kl_pearson_mixture_integral (fun _ : Bool => (1:ℝ)/2)
  (fun b : Bool => if b then 1/4 else 3/4) (fun _ : Unit => 1) (fun _ : Unit => 1)
  (by norm_num) (by intro b; cases b <;> norm_num) (by norm_num) (by norm_num)
  (by norm_num) rfl 1).1
