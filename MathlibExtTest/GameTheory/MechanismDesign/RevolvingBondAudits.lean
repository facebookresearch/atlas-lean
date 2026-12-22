/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevolvingBondAudits
import Mathlib.Tactic

open MathlibExt.GameTheory.RevolvingBondAudits

example : Reach 4 (fun a b => b ≤ a + 2) 2 4 :=
  .audit (.audit .start 2 (by decide) (by decide) (by decide)) 4 (by decide) (by decide) (by decide)
