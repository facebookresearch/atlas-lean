/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.FailedAssemblyPayments
import Mathlib.Tactic

open MathlibExt.GameTheory.FailedAssemblyPayments

example : profit 2 (12 / 5) (1 / 2) (1 / 2) (1 / 2)=0 := by norm_num [profit]
