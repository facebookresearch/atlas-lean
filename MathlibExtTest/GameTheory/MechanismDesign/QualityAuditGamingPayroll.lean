/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.QualityAuditGamingPayroll
import Mathlib.Tactic

open MathlibExt.GameTheory.QualityAuditGamingPayroll

example : net 1 0 (1 / 2) 0=3 / 8 := by norm_num [net]
