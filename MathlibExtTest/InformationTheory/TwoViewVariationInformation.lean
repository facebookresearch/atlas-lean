/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TwoViewVariationInformation

open InformationTheory Finset

-- At crossover rates 1/4 and 1/2, the second read contributes no variation information.
example := by
  have h := (two_view_variation_information (1/4) (1/2) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2.2
  norm_num at h
  exact h
