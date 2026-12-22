/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ExtraSeatChain
import Mathlib.Tactic

open MathlibExt.GameTheory.ExtraSeatChain

example : (relay 5 [(fun i : ℕ => (i : ℝ), 2)]).2=2 := by norm_num [relay]
