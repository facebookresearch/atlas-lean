/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpDiagonalResonanceRatiosOnSupportsThroughEighteen

import Mathlib

open MetaMathlibExt

example : (18 : ℤ) * ((12252240 / 18 : ℕ) : ℤ) = 12252240 :=
  sharp_diagonal_resonance_ratios_on_supports_through_eighteen.1 18 (by decide)
