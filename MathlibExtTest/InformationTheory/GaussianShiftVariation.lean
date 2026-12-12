/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianShiftVariation

open InformationTheory Real
open scoped NNReal

-- Unit-variance means separated by two use the cdf at one standard deviation.
example := (gaussian_shift_variation 0 2 (by norm_num) 1 (by norm_num)).2
