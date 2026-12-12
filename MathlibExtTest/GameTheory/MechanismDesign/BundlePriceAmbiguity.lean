/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BundlePriceAmbiguity
import Mathlib.Tactic

open MathlibExt.GameTheory.BundlePriceAmbiguity

example : revenue 1 3 (1 / 2) (3 / 5) (2 / 5) (1 / 4) = 12 / 5 := by norm_num [revenue]
