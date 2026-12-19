/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EndpointTransportShortfall
import Mathlib.Tactic

open MathlibExt.GameTheory.EndpointTransportShortfall

-- A half at one quarter and a half at three quarters has security and transport cost one quarter.
example : (1 / 2 : ℝ) - ((1 / 2) * (3 / 4) - (1 / 2) * (1 / 4)) = 1 / 4 := by norm_num
