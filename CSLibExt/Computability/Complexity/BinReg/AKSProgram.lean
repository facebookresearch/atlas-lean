/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Defs
public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Main

/-!
# The AKS test as a binary register program

A binary register program computes `Cslib.Algorithms.Lean.AKS.Ref.aksRef` within a number of
steps polynomial in the bit length of its input.
-/

public section

namespace Cslib.Complexity.BinReg

open Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **The AKS test runs in polynomial time on binary register programs.** Some program over
finitely many registers, started with `n` in an input register, halts within a number of steps
polynomial in `Nat.size n` with an output register that is nonzero exactly when `aksRef n`
holds. -/
theorem exists_prog_aksRef : ∃ (R : ℕ) (prog : Stmt R) (iIn iOut : Fin R) (q : Polynomial ℕ),
    ∀ n, ∃ σ' steps, Exec prog (initRegs iIn n) σ' steps ∧ steps ≤ q.eval (Nat.size n) ∧
      aksRef n = decide (σ' iOut ≠ 0) := by
  refine ⟨128, aksProg, 64, 65, Polynomial.C (3000 * 65 ^ 4) * (Polynomial.X + 1) ^ 40,
    fun n => ?_⟩
  obtain ⟨σ', t, he, ht, hq⟩ := (aksProg_spec n).exists_exec
  refine ⟨σ', t, he, ht.trans ?_, hq.symm⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have h1 : 1 ≤ (Nat.size n + 1) ^ 10 := Nat.one_le_pow _ _ (by omega)
  have h2 : bitBudget n + 1 ≤ 65 * (Nat.size n + 1) ^ 10 := by
    unfold bitBudget
    omega
  calc 3000 * (bitBudget n + 1) ^ 4 ≤ 3000 * (65 * (Nat.size n + 1) ^ 10) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4)
    _ = 3000 * 65 ^ 4 * (Nat.size n + 1) ^ 40 := by ring

end Cslib.Complexity.BinReg
