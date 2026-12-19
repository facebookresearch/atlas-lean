/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.BooleanFunctions.DenominatorPreservingTreeProbeMenusForTerminalSeparation

import Mathlib.Tactic
open ProbeSeparation Finset

-- On a three-leaf star the three queries are the singleton leaf cuts. At denominator
-- two give every edge an odd stock. Both menus attaining the required pair distance would
-- force each pair sum in each menu to equal that stock, which is impossible on a triangle.
example (k : ℕ) : ¬ ∃ a b c : ℕ,
    a ≤ 2*k+1 ∧ b ≤ 2*k+1 ∧ c ≤ 2*k+1 ∧
    2*k+1 ≤ a+b ∧ 2*k+1 ≤ b+c ∧ 2*k+1 ≤ c+a ∧
    2*k+1 ≤ (2*k+1-a)+(2*k+1-b) ∧ 2*k+1 ≤ (2*k+1-b)+(2*k+1-c) ∧
    2*k+1 ≤ (2*k+1-c)+(2*k+1-a) := by
  rintro ⟨a,b,c,ha,hb,hc,ab,bc,ca,ab',bc',ca'⟩; omega
