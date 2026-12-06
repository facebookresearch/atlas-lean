/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import Mathlib.Logic.Function.DependsOn
public import MathlibExt.Combinatorics.Ramsey
public import WantedExt.TheoryOfComputation.SearchProblemsWanted

@[expose] public section

set_option autoImplicit false

namespace Cslib.LongChoiceWanted

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.SearchProblemsWanted

/-- The first list stores the dimension `n` in unary as its length; the second stores
`P₀, …, Pₙ₋₂` using the existing Boolean gate-list representation. -/
abbrev LongChoiceInstance := List Bool × List (List (ℕ × ℕ × ℕ))

/-- Valid instances have `n ≥ 1` and `n - 1` single-output circuits. The last gate is
the output, the gate basis is AND, OR, NOT, projections and constants, and `Pᵢ` has
`(i + 2) * n` input bits. The polynomial `p` is fixed across instances. -/
def ValidInstance (p : Polynomial ℕ) (I : LongChoiceInstance) : Prop :=
  1 ≤ I.1.length ∧ I.2.length = I.1.length - 1 ∧
    ∀ i < I.2.length,
      let gates := I.2.getD i []
      gates ≠ [] ∧ gates.length ≤ p.eval I.1.length ∧
        WellFormed ((i + 2) * I.1.length, gates)

/-- Evaluate `Pᵢ` on a tuple of objects, concatenating their bits in order. -/
def evalPredicate (I : LongChoiceInstance) (i : ℕ) (a : List (List Bool)) : Bool :=
  (EvalCircuit a.flatten (I.2.getD i [])).getLast?.getD false

/-- A solution consists of `n + 1` pairwise distinct elements of `{0,1}ⁿ`.
For each `i < n - 1`, the fixed prefix through `aᵢ` gives the same predicate value
for every pair of later elements. -/
def IsSolution (I : LongChoiceInstance) (a : List (List Bool)) : Prop :=
  a.length = I.1.length + 1 ∧ a.Nodup ∧
    (∀ x ∈ a, x.length = I.1.length) ∧
    ∀ i < I.1.length - 1, ∀ j < a.length, ∀ k < a.length,
      i < j → i < k →
        evalPredicate I i (a.take (i + 1) ++ [a.getD j []]) =
          evalPredicate I i (a.take (i + 1) ++ [a.getD k []])

open Classical in
/-- LONG CHOICE on bitstrings, with a fixed polynomial circuit-size bound.
Valid inputs and answers use the canonical repository encodings. Undecodable or
invalid inputs have exactly the empty bitstring as an answer. -/
noncomputable def longChoice (p : Polynomial ℕ) : SearchRel := fun x y =>
  match bitDecode (α := LongChoiceInstance) x with
  | none => decide (y = [])
  | some I =>
    if ValidInstance p I then
      match bitDecode (α := List (List Bool)) y with
      | none => false
      | some a => decide (y = bitEncode a ∧ IsSolution I a)
    else decide (y = [])

/-- Polynomial long choice: total search problems polynomial-time reducible to
LONG CHOICE. A single polynomial bound applies to all instances produced by the
reduction, rather than being chosen separately for each finite instance. -/
def PLC : Set SearchRel :=
  { R | R ∈ TFNP ∧ ∃ p : Polynomial ℕ, SearchRed R (longChoice p) }

/-- The predicate viewed as a function of exactly `i + 2` elements of `{0,1}ⁿ`. -/
def predicate (I : LongChoiceInstance) (i : ℕ)
    (a : Fin (i + 2) → { x : List Bool // x.length = I.1.length }) : Bool :=
  evalPredicate I i (List.ofFn fun k => (a k).val)

/-- Unary instances: each predicate depends only on its last object. -/
def IsUnary (I : LongChoiceInstance) : Prop :=
  ∀ i : Fin (I.1.length - 1),
    DependsOn (predicate I i.val) {Fin.last (i.val + 1)}

/-- Binary instances: for each predicate there is one fixed earlier index `k ≤ i`
which, together with the last object, determines its value on every input tuple. -/
def IsBinary (I : LongChoiceInstance) : Prop :=
  ∀ i : Fin (I.1.length - 1), ∃ k : Fin (i.val + 1),
    DependsOn (predicate I i.val) {k.castSucc, Fin.last (i.val + 1)}

/-- UNARY LONG CHOICE is LONG CHOICE restricted to unary instances. -/
def UnaryLongChoice (p : Polynomial ℕ) (I : LongChoiceInstance)
    (a : List (List Bool)) : Prop :=
  ValidInstance p I ∧ IsUnary I ∧ IsSolution I a

/-- BINARY LONG CHOICE is LONG CHOICE restricted to binary instances. -/
def BinaryLongChoice (p : Polynomial ℕ) (I : LongChoiceInstance)
    (a : List (List Bool)) : Prop :=
  ValidInstance p I ∧ IsBinary I ∧ IsSolution I a

/-- **LONG CHOICE and PLC.** For every fixed polynomial circuit-size bound, LONG CHOICE
is a total search problem: iterated majority choices in `{0,1}ⁿ` yield `n + 1` distinct
objects with the suffix homogeneity specified by `IsSolution`. `PLC` consists of total
search problems reducible to these relations, and `UnaryLongChoice` and `BinaryLongChoice`
are the restrictions defined above.

We use the positive dimension convention `n ≥ 1`, a standard Boolean gate basis,
and unary storage of the dimension so solution length is polynomial in input length.
Malformed inputs receive the empty answer to make the bitstring relation total.

Source: Amol Pasarkar, Christos Papadimitriou and Mihalis Yannakakis,
"Extremal Combinatorics, Iterated Pigeonhole Arguments and Generalizations of PPP",
ITCS 2023, arXiv:2209.07625. -/
public theorem_wanted long_choice_tfnp_wanted (p : Polynomial ℕ) : longChoice p ∈ TFNP

end Cslib.LongChoiceWanted
