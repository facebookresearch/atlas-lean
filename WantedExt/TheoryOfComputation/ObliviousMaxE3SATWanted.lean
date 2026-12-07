/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import WantedExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPCompleteWanted

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.ObliviousMaxE3SAT

open Cslib.Logic.LegacyPL

/-- The affine assignment with seed `s`: variable `i` receives the inner product
of the seed bits with `(1, i)`, using `(n - 1).size` bits for the index. -/
def affineAssignment (n s : ℕ) : List Bool :=
  (List.range n).map fun i =>
    (List.range (n - 1).size).foldl
      (fun b j => Bool.xor b (s.testBit (j + 1) && i.testBit j)) (s.testBit 0)

/-- Enumerate all seeds of the affine sample space on `n` variables. -/
def affineAssignmentList (n : ℕ) : List (List Bool) :=
  (List.range (2 ^ ((n - 1).size + 1))).map (affineAssignment n)

/-- The number of satisfied clause occurrences, reading missing assignment bits
as false and retaining repeated clauses. -/
def satisfiedClauseCount (φ : CNF) (a : List Bool) : ℕ :=
  φ.countP fun C => C.any fun l =>
    @decide (CNFLiteral.Satisfies (fun i => a.getD i false) l)
      (inferInstanceAs (Decidable (a.getD l.1 false = l.2)))

/-- The eight four-literal clauses excluding the eight even-parity assignments
of the four-variable affine space. -/
def fourLiteralCounterexample : CNF :=
  (affineAssignmentList 4).map fun a =>
    (List.range 4).map fun i => (i, !a.getD i false)

/-- **Oblivious MAX-E3SAT approximation from a three-wise independent space.**
The fixed affine generator is polynomial-time on a unary variable-count input
`u`, whose length is `n`. For `n ≥ 1` it lists fewer than `4n` complete
assignments. Under a uniformly chosen list position, every pattern on at most
three distinct variables has probability `2⁻ᵏ`, expressed by an exact count.
For every CNF over these variables with at least `k ≤ 3` distinct literals in
each clause, some listed assignment satisfies at least `1 - 2⁻ᵏ` of its clauses.
The list is independent of the formula. Clauses may be arbitrarily long and
may contain both polarities of a variable. Clause occurrences are counted with
multiplicity; the count inequalities include empty formulas.

For exact-3-CNF, three distinct literals per clause give `7/8`, both as a clause
count and through the existing MAX-3SAT objective on its canonical encoding.
The unary count matches that objective's variable-count convention and makes
polynomial time polynomial in `n`, rather than in the binary length of `n`.

At four variables the space is not four-wise independent: the all-false pattern
has probability `1/8`, rather than `1/16`. Its eight exclusion clauses each have
four distinct literals, but every listed assignment satisfies exactly seven,
so the `15/16` guarantee fails for this same generator.

Source: N. Alon and J. H. Spencer, The Probabilistic Method, fourth edition,
Wiley, 2016. -/
public theorem_wanted oblivious_max_e3sat_approximation :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun u : List Bool => affineAssignmentList u.length) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n),
      (affineAssignmentList n).length < 4 * n ∧
      (∀ a ∈ affineAssignmentList n, a.length = n) ∧
      (∀ (k : ℕ) (_hk : k ≤ 3) (indices : Fin k → Fin n)
          (_hinj : Function.Injective indices) (bits : Fin k → Bool),
        2 ^ k * (affineAssignmentList n).countP (fun a =>
          (List.finRange k).all (fun j => a.getD (indices j).val false == bits j)) =
            (affineAssignmentList n).length) ∧
      (∀ (φ : CNF) (k : ℕ) (_hk : k ≤ 3)
          (_hvars : ∀ C ∈ φ, ∀ l ∈ C, l.1 < n)
          (_hwidth : ∀ C ∈ φ, k ≤ C.toFinset.card),
        ∃ a ∈ affineAssignmentList n,
          (2 ^ k - 1) * φ.length ≤ 2 ^ k * satisfiedClauseCount φ a) ∧
      (∀ (φ : CNF) (_hvars : ∀ C ∈ φ, ∀ l ∈ C, l.1 < n)
          (_hexact : ∀ C ∈ φ, C.length = 3 ∧ C.Nodup),
        ∃ a ∈ affineAssignmentList n,
          7 * φ.length ≤ 8 * satisfiedClauseCount φ a ∧
          7 * (φ.length : ℚ) ≤
            8 * MaxThreeSATMAXSNPComplete.max3SATVal
              (MetaMathlibExt.BitstringEncoding.bitEncode
                (List.replicate n true, φ)) a)) ∧
    (affineAssignmentList 4).length = 8 ∧
    16 * (affineAssignmentList 4).countP (fun a =>
      (List.finRange 4).all (fun j => a.getD j.val false == false)) ≠
        (affineAssignmentList 4).length ∧
    fourLiteralCounterexample.length = 8 ∧
    (∀ C ∈ fourLiteralCounterexample,
      C.length = 4 ∧ C.Nodup ∧ ∀ l ∈ C, l.1 < 4) ∧
    (∀ a ∈ affineAssignmentList 4,
      satisfiedClauseCount fourLiteralCounterexample a = 7 ∧
      16 * satisfiedClauseCount fourLiteralCounterexample a <
        15 * fourLiteralCounterexample.length)

end MetaMathlibExt.Complexity.KeyTheorems.ObliviousMaxE3SAT
