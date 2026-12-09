/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.BipartitePolyaDNA

/-! # Tests for the alternating block model -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.BipartitePolyaDNA

open Domains.Biology.Bioinformatics.BipartitePolyaDNA

example : (inventory (fun c : Fin 2 => c.val + 1) 2).coeff 4 = 1 := by
  simp [inventory, Fin.sum_univ_two, Polynomial.coeff_X_pow]

-- On the smallest even polygon one reflection swaps the two AT positions but fixes the GC
-- positions. Applying the same reflection to both parts would give the wrong orbit count.
example : (blockAction 2).onSum (.sr 0) (.inl 0) = .inl 1 ∧
    (blockAction 2).onSum (.sr 0) (.inr 0) = .inr 0 := by decide

-- Counts checked against the quotient, not just the arithmetic expression defining a coefficient.
example : chainCount 1 2 3 = 1 := by
  rw [chainCount_eq_countByLengths]
  decide

example : chainCount 2 4 4 = 4 := by
  rw [chainCount_eq_countByLengths]
  decide

example : chainCount 3 4 4 = 2 := by
  rw [chainCount_eq_countByLengths]
  decide

example : chainCount 3 5 6 = 12 := by
  rw [chainCount_eq_countByLengths]
  decide

example : chainCount 4 5 5 = 2 := by
  rw [chainCount_eq_countByLengths]
  decide

-- Fewer AT pairs than AT blocks is infeasible.
example : chainCount 2 1 2 = 0 := by
  rw [chainCount_eq_countByLengths]
  decide

-- The zero-power coefficient is independent of the substituted positive exponent.
example : (blockInventory 2 2 ^ 0).coeff 0 = 1 ∧ (blockInventory 2 2 ^ 0).coeff 1 = 0 := by
  simp [Polynomial.coeff_one]

end DomainsTest.Biology.Bioinformatics.BipartitePolyaDNA
