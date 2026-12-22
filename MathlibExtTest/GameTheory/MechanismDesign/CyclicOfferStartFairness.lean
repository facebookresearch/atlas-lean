/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CyclicOfferStartFairness
import Mathlib.Tactic

open MathlibExt.GameTheory.CyclicOfferStartFairness

example : received (1 / 2) (1 / 2) (1 / 2) 1 0 0=4 / 7 := by norm_num [received]
