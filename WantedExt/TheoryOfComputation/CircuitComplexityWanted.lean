/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Circuit.Boolean
public import CSLibExt.Computability.Complexity.ShannonHardFunction
public import Cslib.Computability.Circuit.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.CircuitComplexityWanted

open Cslib.Circuits

/-- The NOT and binary AND/OR gates of the Boolean basis, together with Boolean constants. -/
abbrev DeMorganGate : Type :=
  { g : BooleanGate // g = .not ∨ g = .and 1 ∨ g = .or 1 } ⊕ Bool

/-- Boolean gates retain their arities; constants have arity zero. -/
def deMorganSignature : Signature where
  Op := DeMorganGate
  Arity
    | .inl g => booleanSignature.Arity g.val
    | .inr _ => 0

/-- The existing Boolean interpretation extended by the two constants. -/
def deMorganInterpretation : Interpretation deMorganSignature Bool
  | .inl g, f => booleanInterpretation g.val f
  | .inr b, _ => b

/-- A straight-line De Morgan circuit with one output. `Circuit.size` counts operation gates,
including constants; input wires and output designations cost no gates. -/
abbrev DeMorganCircuit (n : ℕ) : Type :=
  Circuit deMorganSignature n 1

/-- The `i`-th assignment in lexicographic order, with coordinate zero varying slowest. -/
def lexInput (n : ℕ) (i : Fin (2 ^ n)) : Fin n → Bool :=
  fun j => decide ((i.val / 2 ^ (n - 1 - j.val)) % 2 = 1)

/-- The values of a Boolean function at the lexicographically ordered assignments. -/
def truthTable {n : ℕ} (f : (Fin n → Bool) → Bool) : Fin (2 ^ n) → Bool :=
  fun i => f (lexInput n i)

/-- Uses of a wire, counting every gate-argument occurrence and output designation. -/
def fanOut {n m : ℕ} (c : Circuit deMorganSignature n m) (w : Wire n c.size) : ℕ :=
  (Finset.univ.sum fun j : Fin c.size =>
    (Finset.univ.filter fun k : Fin (deMorganSignature.Arity (c.program.lines j).op) =>
      (c.program.lines j).wires k = w).card) +
  (Finset.univ.filter fun o : Fin m => c.outputs o = w).card

/-- Every operation gate has exactly one use, including the root's output designation. -/
def IsFormula {n : ℕ} (c : DeMorganCircuit n) : Prop :=
  ∀ j : Fin c.size, fanOut c (.gate j) = 1

/-- Input-leaf occurrences, including an output that directly selects an input.
Repeated occurrences of the same input variable count separately. -/
def leafSize {n : ℕ} (c : DeMorganCircuit n) : ℕ :=
  (Finset.univ.sum fun j : Fin c.size =>
    (Finset.univ.filter fun k : Fin (deMorganSignature.Arity (c.program.lines j).op) =>
      ∃ i : Fin n, (c.program.lines j).wires k = .input i).card) +
  (Finset.univ.filter fun o : Fin 1 => ∃ i : Fin n, c.outputs o = .input i).card

/-- Circuit complexity, lexicographic truth tables, and formulas with their defining obligations
on the same De Morgan circuit model. -/
structure CircuitComplexitySpecification (n : ℕ) where
  /-- Circuit complexity on each support. -/
  complexityOn : Set (Fin n → Bool) → ((Fin n → Bool) → Bool) → ℕ
  /-- The minimum is attained, and bounds every agreeing circuit's gate count from below. -/
  complexityOn_spec : ∀ (S : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool),
    (∃ c : DeMorganCircuit n,
      c.ComputesOn deMorganInterpretation S (single f) ∧ c.size = complexityOn S f) ∧
    ∀ c : DeMorganCircuit n,
      c.ComputesOn deMorganInterpretation S (single f) → complexityOn S f ≤ c.size
  /-- Circuit complexity on all inputs. -/
  complexity : ((Fin n → Bool) → Bool) → ℕ
  /-- The unrestricted minimum is attained, and bounds every computing circuit from below. -/
  complexity_spec : ∀ f : (Fin n → Bool) → Bool,
    (∃ c : DeMorganCircuit n,
      c.Computes deMorganInterpretation (single f) ∧ c.size = complexity f) ∧
    ∀ c : DeMorganCircuit n,
      c.Computes deMorganInterpretation (single f) → complexity f ≤ c.size
  /-- Every string of length `2 ^ n` corresponds to exactly one Boolean function. -/
  truthTableEquiv : ((Fin n → Bool) → Bool) ≃ (Fin (2 ^ n) → Bool)
  /-- The correspondence lists values in the specified lexicographic order. -/
  truthTableEquiv_apply : ∀ f : (Fin n → Bool) → Bool, truthTableEquiv f = truthTable f
  /-- The predicate identifying De Morgan formulas. -/
  formula : DeMorganCircuit n → Prop
  /-- Formulas are exactly the circuits whose operation gates have fan-out one. -/
  formula_iff : ∀ c : DeMorganCircuit n, formula c ↔ IsFormula c
  /-- The leaf size of each formula. -/
  formulaLeafSize : (c : DeMorganCircuit n) → formula c → ℕ
  /-- Leaf size counts input-leaf occurrences. -/
  formulaLeafSize_eq : ∀ (c : DeMorganCircuit n) (h : formula c),
    formulaLeafSize c h = leafSize c

/-- **Circuit complexity of a Boolean function and truth tables.** For every number of inputs,
construct the attained minimum De Morgan gate counts `CC(f)` on all inputs and `CC_S(f)` on
each support `S`. De Morgan circuits use binary AND, binary OR, NOT and constants,
and count every operation gate. Construct the bijective truth-table correspondence listing
values in lexicographic order, and the formula predicate and leaf size: every formula gate has
fan-out one, and input leaves are counted with multiplicity. Output designations count as wire
uses, so a formula's root has one use. The specification includes zero inputs, with one input
assignment and a one-bit truth table.

Sources: S. Jukna, "Boolean Function Complexity: Advances and Frontiers", Springer, 2012.
V. Kabanets and J.-Y. Cai, "Circuit Minimization Problem", STOC 2000. -/
public def_wanted circuitComplexity (n : ℕ) : CircuitComplexitySpecification n

end Cslib.CircuitComplexityWanted
