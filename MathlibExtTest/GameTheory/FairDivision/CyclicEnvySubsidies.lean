/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.CyclicEnvySubsidies
import Mathlib.Tactic

open MathlibExt.GameTheory.CyclicEnvySubsidies

example : run [-4, 3,-1] 0=2 ∧ run [-4, 3,-1] 2=2 := by norm_num [run]
