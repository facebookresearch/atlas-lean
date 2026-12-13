/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UnanimityReceiptRebate
import Mathlib.Tactic

open MathlibExt.GameTheory.UnanimityReceiptRebate

example : paid ({1, 2} : Finset ℕ) (fun _ s => (s.card : ℝ)) {1, 2}=2 := by norm_num [paid]
