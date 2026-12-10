/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Defs
public import MathlibExt.Computability.Complexity
public import Mathlib.Computability.Encoding

/-!
# Binary register programs run in polynomial time

A binary register program that, started with `n` in its input register, halts within a number
of steps polynomial in the bit length of `n` decides, through its output register, a problem in
`P` on binary-encoded inputs.
-/

public section

namespace Cslib.Complexity.BinReg

theorem mem_P_of_exec {R : ℕ} (prog : Stmt R) (iIn iOut : Fin R) (g : ℕ → Bool)
    (q : Polynomial ℕ)
    (h : ∀ n, ∃ σ' steps, Exec prog (initRegs iIn n) σ' steps ∧
      steps ≤ q.eval (Nat.size n) ∧ g n = decide (σ' iOut ≠ 0)) :
    (fun x : List Bool => g (Computability.decodeNat x)) ∈ MetaMathlibExt.ComplexityTheory.P := by
  sorry

end Cslib.Complexity.BinReg
