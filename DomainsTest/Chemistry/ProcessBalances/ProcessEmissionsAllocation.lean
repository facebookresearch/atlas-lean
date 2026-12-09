/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ProcessBalances.ProcessEmissionsAllocation
import Mathlib.Tactic.NormNum

/-!
# Tests for the allocation of a shared process's emissions

The mass and volume shares of the standard's transport example conserve an illustrative total,
and a second share exists for the mass share.
-/

open Domains.Chemistry.ProcessEmissionsAllocation

/-- The mass share `6/10` and the volume share `3/10` both conserve a total of `10`. -/
example : (6 / 10 : ℝ) * 10 + (1 - 6 / 10) * 10 = 10 ∧
    (3 / 10 : ℝ) * 10 + (1 - 3 / 10) * 10 = 10 :=
  ⟨((process_emissions_allocation 10 (6 / 10) (by norm_num) (by norm_num) (by norm_num)).2.1
      (6 / 10) (by norm_num) (by norm_num)),
    ((process_emissions_allocation 10 (6 / 10) (by norm_num) (by norm_num) (by norm_num)).2.1
      (3 / 10) (by norm_num) (by norm_num))⟩

/-- Some share other than `6/10` also conserves the total. -/
example : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q ≠ 6 / 10 ∧ q * 10 + (1 - q) * 10 = 10 :=
  (process_emissions_allocation 10 (6 / 10) (by norm_num) (by norm_num) (by norm_num)).2.2
