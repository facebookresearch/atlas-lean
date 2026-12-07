/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CSLibExt.Computability.Complexity.Classes

/-!
# Small branching programs for bounded-fan-in circuits

Branching programs may query any input at any node, including querying an input repeatedly.
Their size is the number of query entries in their finite transition table; the two Boolean
exits are fixed labels rather than additional table entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CircuitBranchingProgramWanted

open Cslib.Complexity.Classes

/-- A finite deterministic acyclic branching program on `n` input bits, with Boolean exits.
Every edge to a query node decreases its index; inputs need not be read in any fixed order. -/
structure BranchingProgram (n : ℕ) where
  /-- Number of query entries in the full transition table. -/
  size : ℕ
  /-- Input bit queried at each entry. -/
  query : Fin size → Fin n
  /-- Successor selected by the queried bit: a Boolean exit or another query entry. -/
  next : Fin size → Bool → Bool ⊕ Fin size
  /-- Initial query entry or Boolean exit. -/
  start : Bool ⊕ Fin size
  /-- Query edges point strictly backwards in the table. -/
  acyclic : ∀ (v : Fin size) (b : Bool) (w : Fin size),
    next v b = Sum.inr w → w.val < v.val

/-- Follow at most `fuel` query edges from an entry or exit: return the label at an exit; at a
query, return false if fuel is zero, and otherwise read the selected input bit and follow its
successor with one less unit of fuel. -/
def BranchingProgram.evalFrom {n : ℕ} (P : BranchingProgram n) (assign : Fin n → Bool) :
    ℕ → Bool ⊕ Fin P.size → Bool
  | _, Sum.inl b => b
  | 0, Sum.inr _ => false
  | fuel + 1, Sum.inr v => P.evalFrom assign fuel (P.next v (assign (P.query v)))

/-- Evaluate a branching program from its initial entry on one assignment. -/
def BranchingProgram.eval {n : ℕ} (P : BranchingProgram n) (assign : Fin n → Bool) : Bool :=
  P.evalFrom assign P.size P.start

/-- **Williams–Shalunov circuit simulation.** There is a universal integer `k ≥ 1` such that
every nonempty well-formed circuit of size `s ≥ n` on `n` inputs over NOT, AND, OR and Boolean
constants, with fan-in at most two, has a single equivalent branching program of size at most
`2 ^ (k * sqrt s * (log s) ^ k)`. Circuit size counts all listed gates, including input and
constant gates; the last gate is the designated output. The logarithm is the natural logarithm.

Program size counts all query entries, with the two fixed Boolean exits represented as labels.
Thus a one-gate input circuit has a program of size one, consistent with `log 1 = 0`; constant
circuits can have size-zero programs. No lower-size cutoff or regularized logarithm is used.
`IsModFree` restricts the gate basis to NOT, AND, OR and Boolean constants. Together with
`IsFanInLeTwo`, this is a standard complete Boolean basis, equivalent up to a constant-factor
change in circuit size to the sources' fan-in-two full binary Boolean basis. Correctness means
agreement with the last gate on every input assignment.

Source: Ryan Williams, "Simulating Time With Square-Root Space", STOC (2025),
arXiv:2502.17779, ECCC TR25-017; Yakov Shalunov, "Improved Bounds on the Space Complexity of
Circuit Evaluation", CCC (2026), arXiv:2504.20950. -/
theorem_wanted circuit_branching_program_size_bound :
    ∃ k : ℕ, 1 ≤ k ∧
      ∀ (n s : ℕ) (C : List (ACGate n)),
        n ≤ s → C.length = s → C ≠ [] →
        WellFormedCircuit C → IsModFree C → IsFanInLeTwo C →
        ∃ P : BranchingProgram n,
          (P.size : ℝ) ≤ Real.rpow 2 ((k : ℝ) * Real.sqrt (s : ℝ) *
            (Real.log (s : ℝ)) ^ k) ∧
          ∀ assign : Fin n → Bool,
            (circuitEval C assign).getLast? = some (P.eval assign)

end Cslib.CircuitBranchingProgramWanted
