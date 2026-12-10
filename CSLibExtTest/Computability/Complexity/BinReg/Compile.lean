/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Compile

/-!
# Tests for the polynomial-time simulation of binary register programs

The two-register program `if odd r₀ then r₁ := r₁ + 1 else r₁ := 0` decides whether its input is
odd in two steps, so `mem_P_of_exec` puts parity of binary-encoded inputs in `P`.
-/

public section

namespace CSLibExtTest.Computability.Complexity.BinReg

open Cslib.Complexity.BinReg

/-- **Parity program.** On input `n` in register `0`, set register `1` to `1` if `n` is odd and
to `0` otherwise. -/
def parityProg : Stmt 2 := .ite (.odd 0) (.inc 1) (.zero 1)

/-- **Parity is in `P`.** Deciding whether the natural number a bit list encodes is odd is in
`P`, through `mem_P_of_exec` applied to `parityProg`. -/
theorem parity_mem_P :
    (fun x : List Bool => decide (Computability.decodeNat x % 2 = 1)) ∈
      MetaMathlibExt.ComplexityTheory.P := by
  refine mem_P_of_exec parityProg 0 1 (fun n => decide (n % 2 = 1)) (Polynomial.C 2)
    (fun n => ?_)
  by_cases hn : n % 2 = 1
  · refine ⟨_, _, Exec.iteTrue (by simp [Cond.eval, initRegs, hn]) (Exec.inc 1 _), by simp, ?_⟩
    simp [initRegs, hn]
  · refine ⟨_, _, Exec.iteFalse (by simp [Cond.eval, initRegs, hn]) (Exec.zero 1 _), by simp, ?_⟩
    simp [hn]

end CSLibExtTest.Computability.Complexity.BinReg
