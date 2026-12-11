/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSqrtTwo
import Mathlib.Tactic.NormNum

open MetaMathlibExt

example : {r : ℚ | |Real.sqrt 2-r| < 1/(3*(r.den:ℝ)^2)}.Finite :=
  silver_hurwitz_sharp.2 3 (by norm_num [Real.sqrt_lt'])
