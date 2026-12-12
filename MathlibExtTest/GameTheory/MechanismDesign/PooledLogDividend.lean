/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PooledLogDividend
import Mathlib.Tactic

open MathlibExt.GameTheory.PooledLogDividend

example : gain (fun _ : Unit => 1) (fun _ _ : Unit => 1) (fun _ => 1) ()=0 := by simp [gain]
