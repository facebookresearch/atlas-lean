/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BiasedPickTieSpectrum
import Mathlib.Tactic

open MathlibExt.GameTheory.BiasedPickTieSpectrum

example : ((1 / 2 : ℝ) - 1 / 3) * ((1 / 2 : ℝ) - 2 / 3) < 0 := by norm_num
