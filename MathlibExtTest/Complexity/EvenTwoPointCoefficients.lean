/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenTwoPointCoefficients
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := even_two_point_coefficients (3/2) (7/4) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) 3
