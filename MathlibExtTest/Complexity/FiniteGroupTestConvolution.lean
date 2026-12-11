/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteGroupTestConvolution
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f g : ZMod 4 → ℂ) (χ : AddChar (ZMod 4) ℂ) := finite_group_test_convolution f g χ
