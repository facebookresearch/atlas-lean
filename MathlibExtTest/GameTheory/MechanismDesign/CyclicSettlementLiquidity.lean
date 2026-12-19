/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CyclicSettlementLiquidity
import Mathlib.Tactic

open MathlibExt.GameTheory.CyclicSettlementLiquidity

example : ∃ r : Fin 2 → ℕ, Function.Injective r ∧ cash (fun _ => 3) r = 3 := by
  obtain ⟨r, inj, e⟩ := (liquidity (n := 1) (fun _ => 3) (by intro i; norm_num)).2.2.1
  exact ⟨r, inj, by simpa using e⟩
