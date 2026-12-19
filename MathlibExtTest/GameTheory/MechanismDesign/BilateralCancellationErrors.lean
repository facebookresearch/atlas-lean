/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BilateralCancellationErrors
import Mathlib.Tactic

open MathlibExt.GameTheory.BilateralCancellationErrors

example : errors (3 / 4) (1 / 4)=(1 / 8, 1 / 16) := by norm_num [errors]
