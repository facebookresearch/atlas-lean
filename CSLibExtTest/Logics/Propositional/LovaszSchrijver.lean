/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.LovaszSchrijver

namespace Cslib.Logic.LovaszSchrijver

open MvPolynomial

noncomputable section

private def original : Variable Unit := .inl ()
private def twin : Variable Unit := .inr ()

-- Squares of arbitrary polynomials need no premises in LS+, but are not LS lines.
private def squareProof : Proof Unit := #[⟨(X original - 1) ^ 2, .square (X original - 1)⟩]

example : squareProof.Proves .lsPlus ∅ ((X original - 1) ^ 2) := by
  refine ⟨by decide, ?_, rfl⟩
  intro i hi
  have h : i = 0 := by
    change i < 1 at hi
    omega
  subst i
  simp [squareProof, Proof.ValidAt]

example : ¬ squareProof.ValidAt .ls ∅ 0 := by simp [squareProof, Proof.ValidAt]

-- Even a forward reference to an arithmetically correct polynomial is not a proof line.
private def selfReference : Proof Unit := #[⟨0, .add 0 0⟩]
example : ¬ selfReference.ValidAt .ls ∅ 0 := by simp [selfReference, Proof.ValidAt]

-- Multiplying zero still contributes to the variable-multiplication nesting depth.
private def rankProof : Proof Unit := #[
  ⟨1, .axiom .one⟩, ⟨0, .hypothesis⟩, ⟨0, .multiply 1 0 (.scalar 1)⟩,
  ⟨X twin, .axiom (.lower twin)⟩,
  ⟨0, .multiply 2 3 (.variable twin)⟩, ⟨0, .multiply 4 3 (.variable twin)⟩]

example : rankProof.Proves .ls ({0} : Set (Polynomial Unit)) 0 := by
  refine ⟨by decide, ?_, rfl⟩
  intro i hi
  change i < 6 at hi
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rankProof, Proof.ValidAt, Proof.polynomialAt, Axiom.polynomial,
      Factor.allowed, Factor.polynomial]

example : rankProof.rank = 2 := by decide +kernel
example : rankProof.degree = 1 := by simp [rankProof, Proof.degree]

-- A scalar must be strictly positive, even though a zero hypothesis is nonnegative.
example : ¬ (Factor.scalar 0 : Factor Unit).allowed := by simp [Factor.allowed]

-- An indicated twin multiplier is not a valid justification if the right premise is the original.
private def wrongFactor : Proof Unit := #[
  ⟨1, .axiom .one⟩, ⟨X original, .axiom (.lower original)⟩,
  ⟨X original, .multiply 0 1 (.variable twin)⟩]

example : ¬ wrongFactor.ValidAt .ls ∅ 2 := by
  simp [wrongFactor, Proof.ValidAt, Proof.polynomialAt, Factor.allowed, Factor.polynomial,
    original, twin]

-- The multiplier restriction applies to actual proof lines, not just factor values in isolation.
private def zeroScalar : Proof Unit := #[
  ⟨1, .axiom .one⟩, ⟨0, .hypothesis⟩, ⟨0, .multiply 0 1 (.scalar 0)⟩]

example : ¬ zeroScalar.ValidAt .ls ({0} : Set (Polynomial Unit)) 2 := by
  simp [zeroScalar, Proof.ValidAt, Factor.allowed]

-- The twin equation is offered with either sign, not just a nonnegative lower bound.
example : (Axiom.twins () true).polynomial =
    -(X original + X twin - 1 : Polynomial Unit) := rfl

end

end Cslib.Logic.LovaszSchrijver
