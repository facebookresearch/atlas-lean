/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InvoiceAcceleration
import Mathlib.Tactic

open MathlibExt.GameTheory.InvoiceAcceleration

example : order 12 3 3 (1 / 4) = 3 := by norm_num [order]
