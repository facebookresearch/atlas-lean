/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Defs
public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref

/-!
# The AKS test as a binary register program

A binary register program computes `Cslib.Algorithms.Lean.AKS.Ref.aksRef` within a number of
steps polynomial in the bit length of its input.
-/

public section

namespace Cslib.Complexity.BinReg

open Cslib.Algorithms.Lean.AKS.Ref

theorem exists_prog_aksRef : ∃ (R : ℕ) (prog : Stmt R) (iIn iOut : Fin R) (q : Polynomial ℕ),
    ∀ n, ∃ σ' steps, Exec prog (initRegs iIn n) σ' steps ∧ steps ≤ q.eval (Nat.size n) ∧
      aksRef n = decide (σ' iOut ≠ 0) := by
  sorry

end Cslib.Complexity.BinReg
