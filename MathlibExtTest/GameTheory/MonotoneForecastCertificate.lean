/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MonotoneForecastCertificate
import Mathlib.Tactic

open MathlibExt.GameTheory.MonotoneForecastCertificate

example : (1 * (1 : ℝ) + 3 * 0) / (1 + 3) = 1 / 4 := by norm_num
