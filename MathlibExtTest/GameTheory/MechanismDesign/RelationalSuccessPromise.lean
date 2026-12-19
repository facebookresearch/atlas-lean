/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RelationalSuccessPromise
import Mathlib.Tactic

open MathlibExt.GameTheory.RelationalSuccessPromise

example : Enforces 1 0 1 0 4 (1 / 2) 0 1 := by norm_num [Enforces]
