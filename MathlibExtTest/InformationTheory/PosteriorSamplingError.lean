/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PosteriorSamplingError

open InformationTheory

-- With a one-quarter posterior, two independent guesses disagree with probability 3/8.
example : 2*(1/4:ℝ)*(1-1/4) = 3/8 := by norm_num
example := posterior_sampling_error (fun _ : Unit => (1:ℝ))
  (fun (_ : Unit) (b : Bool) => if b then 1/4 else 3/4) (by norm_num)
  (by intro y j; cases j <;> norm_num) (by norm_num)
