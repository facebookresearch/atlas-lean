/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.WordDisequations

/-! # Tests for the positive word-disequation reduction -/

namespace Cslib.AutomatedReasoning.StringConstraints

open WordEq

private def assignment (x y z : List Bool) : Unit ⊕ DisequationSlot → List Bool
  | .inl _ => [true, false]
  | .inr .prefix => x
  | .inr .leftTail => y
  | .inr .rightTail => z

private def bits : List Bool := [false, true]

private theorem mem_bits (a : Bool) : a ∈ bits := by
  cases a <;> decide

private def longerLeft : WordEq Bool Unit :=
  ⟨[.inr (), .inl true, .inl false], [.inr ()]⟩

private def longerRight : WordEq Bool Unit := ⟨longerLeft.rhs, longerLeft.lhs⟩

example : satB (assignment [false] [] []) (longerLeft.disequationFormula bits) = true := by
  decide +kernel

example : satB (assignment [false] [] []) (longerRight.disequationFormula bits) = true := by
  decide +kernel

example : satB (assignment [] [] []) (longerLeft.disequationFormula bits) = false := by
  decide +kernel

private def mismatch : WordEq Bool Unit :=
  ⟨[.inr (), .inl false, .inl false], [.inr (), .inl true, .inl true, .inl true]⟩

example : satB (assignment [true, false] [false] [true, true])
    (mismatch.disequationFormula bits) = true := by
  decide +kernel

example : satB (assignment [true, false] [true, true] [false])
    (mismatch.disequationFormula bits) = false := by
  decide +kernel

example : satB (assignment [true] [false, false] [true, true, true])
    (mismatch.disequationFormula bits) = false := by
  decide +kernel

private def equal : WordEq Bool Unit := ⟨mismatch.lhs, mismatch.lhs⟩

example : satB (assignment [true, false] [false] [false])
    (equal.disequationFormula bits) = false := by
  decide +kernel

example (τ : Unit ⊕ DisequationSlot → List Bool) : ¬Sat τ (equal.disequationFormula bits) := by
  intro h
  exact (equal.not_satisfies_iff_exists_sat_disequationFormula _ mem_bits).mpr
    ⟨τ, fun _ => rfl, h⟩ rfl

private def unary : WordEq Unit Empty := ⟨[], [.inl (), .inl ()]⟩

example : satB (fun _ => [()]) (unary.disequationFormula [()]) = true := by
  decide +kernel

private def emptyAlphabet : WordEq Empty Unit := ⟨[.inr ()], []⟩

example : satB (fun _ => []) (emptyAlphabet.disequationFormula []) = false := by
  decide +kernel

open Cslib.Logic.PL WordEquationProposition

private def bothDisequations : Proposition (WordEq Bool Unit) :=
  .and (Proposition.neg (.atom longerLeft)) (Proposition.neg (.atom mismatch))

private def twoWitnesses : ExtendedVars Bool Unit → List Bool
  | .inl _ => [true, false]
  | .inr (e, s) =>
    if e.rhs.length = 1 then assignment [false] [] [] (.inr s)
    else assignment [true, false] [false] [true, true] (.inr s)

example : satB twoWitnesses (toPositive bits bothDisequations) = true := by
  decide +kernel

example : satB (fun
    | .inl _ => [true, false]
    | .inr (_, s) => assignment [false] [] [] (.inr s))
    (toPositive bits bothDisequations) = false := by
  decide +kernel

example : satB twoWitnesses
    (toPositive bits (.imp (.atom longerLeft) (.atom mismatch))) = true := by
  decide +kernel

example : satB twoWitnesses
    (toPositive bits (.imp (.atom equal) (.atom mismatch))) = false := by
  decide +kernel

-- Negating a conjunction allows either negative operand; negating a
-- disjunction requires both. The true equality distinguishes these cases.
example : satB twoWitnesses (toPositive bits
    (Proposition.neg (.and (.atom equal) (.atom mismatch)))) = true := by
  decide +kernel

example : satB twoWitnesses (toPositive bits
    (Proposition.neg (.or (.atom equal) (.atom mismatch)))) = false := by
  decide +kernel

-- A negative implication needs a true premise and a false conclusion.
example : satB twoWitnesses (toPositive bits
    (Proposition.neg (.imp (.atom equal) (.atom mismatch)))) = true := by
  decide +kernel

example : satB twoWitnesses (toPositive bits
    (Proposition.neg (.imp (.atom longerLeft) (.atom mismatch)))) = false := by
  decide +kernel

-- The bundled elimination theorem applies to the two-letter alphabet listed by `bits`.
example (e : WordEq Bool Unit) :
    (∃ σ : Unit → List Bool, ¬e.Satisfies σ) ↔
      ∃ τ : Unit ⊕ DisequationSlot → List Bool,
        Cslib.Logic.PL.Sat τ (e.disequationFormula bits) :=
  (WordEquationProposition.word_disequation_elimination bits mem_bits).1 e

end Cslib.AutomatedReasoning.StringConstraints
