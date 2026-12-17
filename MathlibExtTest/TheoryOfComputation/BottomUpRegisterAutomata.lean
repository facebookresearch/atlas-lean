/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.TheoryOfComputation.BottomUpRegisterAutomata
import Mathlib.Data.Set.Finite.Lattice

/-!
# Tests for deterministic bottom-up register automata

The private fixtures in
`MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata` use an empty operation language
with natural-number constants and projections. A two-register automaton swaps its registers,
producing different outputs on a leaf and its unary extension. Two transitions for the unary
symbol have different child states, so their determinism uses the child-state hypothesis.
Other symbols have a missing transition or a reachable root with an undefined output.
A zero-register specialization checks a constant output on both nullary and unary trees.

The private fixtures and their reachability witnesses are:

- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.algebra`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.seedTransition`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.unaryTransition`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.rank`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.transitions`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.fixture`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.fixture_deterministic`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.leaf`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.node`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.leaf_reaches`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.node_reaches`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.values`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.swap`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.projection`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.twoRegisters`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.base`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.moved`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.base_output`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.moved_output`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.hidden_reaches`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.constantOutput`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.zeroRegisters`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.zeroBase`
- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.zeroMoved`

## Main results

`MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.exists_distinct_outputs`
exhibits different outputs on two trees of a functional automaton. The examples apply
`Cslib.BottomUpRegisterAutomataWanted.bottom_up_register_automata_deterministic_functional`
to identify arbitrary semantic outputs with the concrete values, and check the two kinds of
undefined behavior.

## Reference

Adrien Boiret, Radosław Piórkowski and Janusz Schmude,
"Reducing Transducer Equivalence to Register Automata Problems Solved by
\"Hilbert Method\"", FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48; arXiv:1806.04361v2, Section 2
(algebras, polynomial functions, register automata).
-/

public section

open Cslib.BottomUpRegisterAutomataWanted

namespace MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata

private def algebra : RegisterAlgebra ℕ where
  language := FirstOrder.Language.empty
  algebraic := inferInstance
  finite_operations := inferInstance
  interpretation := FirstOrder.Language.emptyStructure

private def seedTransition (n : ℕ) (values : Fin n → ℕ) :
    RegisterTransition algebra Bool 0 n where
  children := Fin.elim0
  parent := false
  update := fun _ => values
  polynomial := fun j => ⟨.var (.inl (values j)), fun _ => rfl⟩

private def unaryTransition (n : ℕ) (reindex : Fin n → Fin n) (parent : Bool)
    (child : Bool := false) :
    RegisterTransition algebra Bool 1 n where
  children := fun _ => child
  parent := parent
  update := fun rs j => rs (0, reindex j)
  polynomial := fun j => ⟨.var (.inr (0, reindex j)), fun _ => rfl⟩

private def rank : Bool × Bool → ℕ
  | (false, false) => 0
  | _ => 1

private def transitions (n : ℕ) (values : Fin n → ℕ) (reindex : Fin n → Fin n) :
    (a : Bool × Bool) → Set (RegisterTransition algebra Bool (rank a) n)
  | (false, false) => {seedTransition n values}
  | (false, true) => {unaryTransition n reindex false, unaryTransition n id false true}
  | (true, false) => {unaryTransition n id true}
  | (true, true) => ∅

private def fixture (n : ℕ) (values : Fin n → ℕ) (reindex : Fin n → Fin n)
    (output : {f : (Fin n → ℕ) → ℕ // algebra.IsPolynomial f}) :
    BottomUpRegisterAutomaton algebra Bool (Bool × Bool) where
  finite_states := inferInstance
  finite_alphabet := inferInstance
  rank := rank
  registers := n
  transitions := transitions n values reindex
  finite_transitions := by
    have hf : ∀ a, (transitions n values reindex a).Finite := by
      rintro ⟨b, c⟩
      cases b <;> cases c
      · exact Set.finite_singleton _
      · exact (Set.finite_singleton _).insert _
      · exact Set.finite_singleton _
      · exact Set.finite_empty
    apply (Set.finite_iUnion fun a => (hf a).image (Sigma.mk a)).subset
    rintro ⟨a, d⟩ hd
    exact Set.mem_iUnion.mpr ⟨a, ⟨d, hd, rfl⟩⟩
  out := fun q => if q then none else some output

private theorem fixture_deterministic (n : ℕ) (values : Fin n → ℕ)
    (reindex : Fin n → Fin n)
    (output : {f : (Fin n → ℕ) → ℕ // algebra.IsPolynomial f}) :
    (fixture n values reindex output).Deterministic := by
  rintro ⟨b, c⟩ d e hd he hchildren
  cases b <;> cases c
  · exact Eq.trans hd (Eq.symm he)
  · rcases hd with rfl | rfl <;> rcases he with rfl | rfl
    · rfl
    · have h : false = true := congrFun hchildren (0 : Fin 1)
      cases h
    · have h : true = false := congrFun hchildren (0 : Fin 1)
      cases h
    · rfl
  · exact Eq.trans hd (Eq.symm he)
  · exact False.elim hd

private def leaf (n : ℕ) (values : Fin n → ℕ) (reindex : Fin n → Fin n)
    (output : {f : (Fin n → ℕ) → ℕ // algebra.IsPolynomial f}) :
    (fixture n values reindex output).Tree :=
  WType.mk (false, false) Fin.elim0

private def node (n : ℕ) (values : Fin n → ℕ) (reindex : Fin n → Fin n)
    (output : {f : (Fin n → ℕ) → ℕ // algebra.IsPolynomial f})
    (a : Bool × Bool) (t : (fixture n values reindex output).Tree) :
    (fixture n values reindex output).Tree :=
  WType.mk a (fun _ => t)

private theorem leaf_reaches (n : ℕ) (values : Fin n → ℕ) (reindex : Fin n → Fin n)
    (output : {f : (Fin n → ℕ) → ℕ // algebra.IsPolynomial f}) :
    (fixture n values reindex output).Reaches (leaf n values reindex output) false values := by
  exact .step (M := fixture n values reindex output) (false, false)
    (seedTransition n values) rfl Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private theorem node_reaches (n : ℕ) (values : Fin n → ℕ) (reindex : Fin n → Fin n)
    (output : {f : (Fin n → ℕ) → ℕ // algebra.IsPolynomial f})
    {t : (fixture n values reindex output).Tree} {rs : Fin n → ℕ}
    (h : (fixture n values reindex output).Reaches t false rs) :
    (fixture n values reindex output).Reaches
      (node n values reindex output (false, true) t) false (fun j => rs (reindex j)) := by
  exact .step (false, true) (unaryTransition n reindex false) (Or.inl rfl)
    (fun _ => t) (fun _ => rs) (fun _ => h)

private def values : Fin 2 → ℕ := fun j => if j = 0 then 1 else 2

private def swap : Fin 2 → Fin 2 := fun j => if j = 0 then 1 else 0

private def projection : {f : (Fin 2 → ℕ) → ℕ // algebra.IsPolynomial f} :=
  ⟨fun rs => rs 0, ⟨.var (.inr 0), fun _ => rfl⟩⟩

private abbrev twoRegisters := fixture 2 values swap projection

private abbrev base := leaf 2 values swap projection

private abbrev moved := node 2 values swap projection (false, true) base

private theorem base_output : twoRegisters.Semantics base 1 :=
  ⟨false, values, projection, leaf_reaches 2 values swap projection, rfl, rfl⟩

private theorem moved_output : twoRegisters.Semantics moved 2 :=
  ⟨false, _, projection,
    node_reaches 2 values swap projection (leaf_reaches 2 values swap projection), rfl, rfl⟩

/-- `MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata.exists_distinct_outputs`
exhibits a functional automaton with different outputs on two trees. -/
public theorem exists_distinct_outputs :
    ∃ (alg : RegisterAlgebra ℕ) (M : BottomUpRegisterAutomaton alg Bool (Bool × Bool))
      (t u : M.Tree), M.Functional ∧ M.Semantics t 1 ∧ M.Semantics u 2 :=
  ⟨algebra, twoRegisters, base, moved,
    bottom_up_register_automata_deterministic_functional algebra twoRegisters
      (fixture_deterministic 2 values swap projection), base_output, moved_output⟩

example (y : ℕ) (h : twoRegisters.Semantics base y) : y = 1 :=
  bottom_up_register_automata_deterministic_functional algebra twoRegisters
    (fixture_deterministic 2 values swap projection) base y 1 h base_output

example (y : ℕ) (h : twoRegisters.Semantics moved y) : y = 2 :=
  bottom_up_register_automata_deterministic_functional algebra twoRegisters
    (fixture_deterministic 2 values swap projection) moved y 2 h moved_output

example : ¬ twoRegisters.Semantics base 2 := by
  intro h
  have h21 := bottom_up_register_automata_deterministic_functional algebra twoRegisters
    (fixture_deterministic 2 values swap projection) base 2 1 h base_output
  exact (by decide : (2 : ℕ) ≠ 1) h21

private theorem hidden_reaches : twoRegisters.Reaches
    (node 2 values swap projection (true, false) base) true values := by
  exact .step (true, false) (unaryTransition 2 id true) rfl
    (fun _ => base) (fun _ => values) (fun _ => leaf_reaches 2 values swap projection)

example (y : ℕ) (h : twoRegisters.Semantics
    (node 2 values swap projection (false, true)
      (node 2 values swap projection (true, false) base)) y) : y = 1 := by
  apply bottom_up_register_automata_deterministic_functional algebra twoRegisters
    (fixture_deterministic 2 values swap projection) _ y 1 h
  refine ⟨false, values, projection, ?_, rfl, rfl⟩
  exact .step (false, true) (unaryTransition 2 id false true) (Or.inr rfl)
    (fun _ => node 2 values swap projection (true, false) base)
    (fun _ => values) (fun _ => hidden_reaches)

example (y : ℕ) : ¬ twoRegisters.Semantics
    (node 2 values swap projection (true, false) base) y := by
  rintro ⟨q, rs, f, hr, hout, _⟩
  cases hr with
  | step a d hd ts rs hc =>
    have hd' : d = unaryTransition 2 id true := hd
    subst d
    cases hout

example (q : Bool) (rs : Fin 2 → ℕ) : ¬ twoRegisters.Reaches
    (node 2 values swap projection (true, true) base) q rs := by
  intro hr
  cases hr with
  | step a d hd ts rs hc => exact hd

private def constantOutput : {f : (Fin 0 → ℕ) → ℕ // algebra.IsPolynomial f} :=
  ⟨fun _ => 7, ⟨.var (.inl 7), fun _ => rfl⟩⟩

private abbrev zeroRegisters := fixture 0 Fin.elim0 id constantOutput

private abbrev zeroBase := leaf 0 Fin.elim0 id constantOutput

private abbrev zeroMoved := node 0 Fin.elim0 id constantOutput (false, true) zeroBase

example (y : ℕ) (h : zeroRegisters.Semantics zeroBase y) : y = 7 := by
  apply bottom_up_register_automata_deterministic_functional algebra zeroRegisters
    (fixture_deterministic 0 Fin.elim0 id constantOutput) zeroBase y 7 h
  exact ⟨false, _, constantOutput, leaf_reaches 0 Fin.elim0 id constantOutput, rfl, rfl⟩

example (y : ℕ) (h : zeroRegisters.Semantics zeroMoved y) : y = 7 := by
  apply bottom_up_register_automata_deterministic_functional algebra zeroRegisters
    (fixture_deterministic 0 Fin.elim0 id constantOutput) zeroMoved y 7 h
  exact ⟨false, _, constantOutput,
    node_reaches 0 Fin.elim0 id constantOutput (leaf_reaches 0 Fin.elim0 id constantOutput),
    rfl, rfl⟩

end MathlibExtTest.TheoryOfComputation.BottomUpRegisterAutomata
