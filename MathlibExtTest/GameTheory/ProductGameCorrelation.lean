/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ProductGameCorrelation
import Mathlib.Tactic

open MathlibExt.GameTheory.ProductGameCorrelation

example : reward (1 / 2) (1 / 2) (1 / 4) 2 0 0 2 = 0 := by norm_num [reward]
