/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PRIMES is in P

Source:
M. Agrawal, N. Kayal, and N. Saxena, "PRIMES is in P", Annals of Mathematics 160 (2004),
781-793.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Nat.Prime.Basic
import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Correct
import CSLibExt.Algorithms.Lean.NumberTheory.AKS.RefCorrect
import CSLibExt.Computability.Complexity.BinReg.Compile
import CSLibExt.Computability.Complexity.BinReg.AKSProgram

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PrimesInP

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# PRIMES is in P

The language of prime numbers, with the natural number decoded from its canonical binary
bitstring encoding, is decidable in deterministic polynomial time. Undecodable bitstrings are
no-instances. This is the AKS theorem: primality testing is in P.

The proof runs the AKS test (`Cslib.Algorithms.Lean.AKS.aksTest`), which accepts exactly the
primes (`Cslib.Algorithms.Lean.AKS.aksTest_iff_prime`), in its arithmetic form
(`Cslib.Algorithms.Lean.AKS.Ref.aksRef`) as a binary register program
(`Cslib.Complexity.BinReg.exists_prog_aksRef`), whose polynomial step bound gives a polynomial-time
multi-stack Turing machine (`Cslib.Complexity.BinReg.mem_P_of_exec`).
-/

open Classical in
/-- **The primality decision problem.** The primality decision problem is the decision problem
that accepts a bitstring $x$ exactly when decoding $x$ with the canonical bitstring encoding of
the natural numbers (Mathlib's binary encoding) yields a prime number, and rejects $x$ otherwise.
-/
noncomputable def primesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ) x with
  | some n => decide (Nat.Prime n)
  | none => false

/-- **PRIMES is in P.** The primality decision problem, which accepts a bitstring exactly when it
decodes to a prime number under the canonical bitstring encoding of the natural numbers, belongs
to the complexity class P.

Source: M. Agrawal, N. Kayal, and N. Saxena, "PRIMES is in P", Annals
of Mathematics 160 (2004), 781-793. -/
public theorem primes_in_P :
    primesDec ∈ MetaMathlibExt.ComplexityTheory.P := by
  obtain ⟨R, prog, iIn, iOut, q, h⟩ := Cslib.Complexity.BinReg.exists_prog_aksRef
  have hP := Cslib.Complexity.BinReg.mem_P_of_exec prog iIn iOut
    Cslib.Algorithms.Lean.AKS.Ref.aksRef q h
  convert hP using 1
  funext x
  rw [Cslib.Algorithms.Lean.AKS.Ref.aksRef_eq_aksTest]
  change decide (Nat.Prime (Computability.decodeNat x)) = _
  exact Bool.eq_iff_iff.mpr
    (by simpa using (Cslib.Algorithms.Lean.AKS.aksTest_iff_prime _).symm)

end MetaMathlibExt.Complexity.KeyTheorems.PrimesInP
