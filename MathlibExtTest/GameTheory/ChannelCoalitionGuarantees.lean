/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ChannelCoalitionGuarantees
import Mathlib.Tactic

open MathlibExt.GameTheory.ChannelCoalitionGuarantees

example : serves (1 / 4) (fun _ : Unit => 1 / 8) (fun _ => 1 / 4) := by norm_num [serves]
