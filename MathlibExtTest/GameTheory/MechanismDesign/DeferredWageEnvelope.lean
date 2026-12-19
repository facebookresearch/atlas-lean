/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DeferredWageEnvelope
import Mathlib.Tactic

open MathlibExt.GameTheory.DeferredWageEnvelope

example : Retains 0 (fun _ => 2) (fun _ => 0) := by simp [Retains]
