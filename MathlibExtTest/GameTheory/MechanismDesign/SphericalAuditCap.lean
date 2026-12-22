/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SphericalAuditCap
import Mathlib.Tactic

open MathlibExt.GameTheory.SphericalAuditCap

example : expected (1 / 6) ![1, 0, 0] 0=2 / 3 := by norm_num [expected, Fin.sum_univ_three]
