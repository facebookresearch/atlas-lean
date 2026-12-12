/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AsymmetricGridMixtures
import Mathlib.Tactic

open MathlibExt.GameTheory.AsymmetricGridMixtures

example : (2 : ℝ) * 4 * (1 / 3) / (2 + 4)=4 / 9 := by norm_num
