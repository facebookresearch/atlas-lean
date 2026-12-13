/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DeadlineCompressionReadout
import Mathlib.Tactic

open MathlibExt.GameTheory.DeadlineCompressionReadout

example : timely [(0, 2), (1, 0), (2, 1)] 1 0=1 := by decide
