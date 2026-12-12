/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MixedFinalOfferArbitration
import Mathlib.Tactic

open MathlibExt.GameTheory.MixedFinalOfferArbitration

example : award 1 (1 / 2) 1 1 = 0 := by norm_num [award]
