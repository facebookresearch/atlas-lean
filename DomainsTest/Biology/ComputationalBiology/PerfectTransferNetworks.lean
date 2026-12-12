/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.PerfectTransferNetworks
import Mathlib.Tactic.NormNum

/-!
# Tests for the perfect-transfer-network completion bounds

Concrete first-appearance counts over three characters.
-/

open Domains.Biology.ComputationalBiology.PerfectTransferNetworks

-- Three characters with first-appearance counts 3, 1 and 2.
private def A : Fin 3 → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 2

-- Lower quantity max(2, 0, 1) = 2.
example : transferLower A = 2 := by decide

-- Upper quantity 2 + 0 + 1 = 3.
example : transferUpper A = 3 := by decide

-- The factor-|C| ratio: upper ≤ 3 · lower.
example : transferUpper A ≤ Fintype.card (Fin 3) • transferLower A :=
  transferUpper_le_card_nsmul_transferLower A

-- A single first appearance per character makes both quantities zero.
example : transferLower (fun _ : Fin 3 => 1) = 0 ∧ transferUpper (fun _ : Fin 3 => 1) = 0 :=
  transfer_bounds_eq_zero_of_single (fun _ => rfl)
