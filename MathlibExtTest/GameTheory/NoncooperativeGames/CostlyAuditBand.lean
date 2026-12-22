/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CostlyAuditBand
import Mathlib.Tactic

open MathlibExt.GameTheory.CostlyAuditBand

example : deterrent 3 0=0 := by norm_num [deterrent]
