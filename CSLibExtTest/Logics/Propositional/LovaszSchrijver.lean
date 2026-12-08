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

-- A positive scalar factor needs no premise line: half of a variable is an LS line from no
-- hypotheses. Were the scalar a premise line, every line derived from the axioms alone without the
-- square rule would have integer coefficients.
private def halfProof : Proof Unit := #[
  ⟨X original, .axiom (.lower original)⟩,
  ⟨C (1 / 2) * X original, .multiply 0 0 (.scalar (1 / 2))⟩]

example : halfProof.ValidAt .ls ∅ 1 := by
  simp [halfProof, Proof.ValidAt, Proof.polynomialAt, Factor.allowed, Factor.polynomial, mul_comm]

example : halfProof.Proves .ls ∅ (C (1 / 2) * X original) := by
  refine ⟨by decide, ?_, rfl⟩
  intro i hi
  change i < 2 at hi
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl | rfl <;>
    simp [halfProof, Proof.ValidAt, Proof.polynomialAt, Axiom.polynomial, Factor.allowed,
      Factor.polynomial, mul_comm]

-- A scalar step reads neither its right index nor the rank of that line: here the right index
-- points past the end of the proof, and the step keeps the rank of its left line.
private def scaledSquare : Proof Unit := #[
  ⟨X original, .axiom (.lower original)⟩,
  ⟨X original * X original, .multiply 0 0 (.variable original)⟩,
  ⟨X original * X original * C (1 / 2), .multiply 1 7 (.scalar (1 / 2))⟩]

example : scaledSquare.ValidAt .ls ∅ 2 := by
  simp [scaledSquare, Proof.ValidAt, Proof.polynomialAt, Factor.allowed, Factor.polynomial]

example : scaledSquare.rankAt 2 = 1 := by decide +kernel

-- A variable step still needs its right line to be an earlier one, even when the polynomials match.
private def forwardVariable : Proof Unit := #[
  ⟨X original, .axiom (.lower original)⟩,
  ⟨X original * X original, .multiply 0 2 (.variable original)⟩,
  ⟨X original, .axiom (.lower original)⟩]

example : ¬ forwardVariable.ValidAt .ls ∅ 1 := by simp [forwardVariable, Proof.ValidAt]

-- The twin equation is offered with either sign, not just a nonnegative lower bound.
example : (Axiom.twins () true).polynomial =
    -(X original + X twin - 1 : Polynomial Unit) := rfl

-- Count the nonzero terms of x² - x separately, charging the exponent as repeated factors.
private theorem quadratic_size :
    Proof.polynomialSize (X original ^ 2 - X original : Polynomial Unit) = 5 := by
  classical
  have hd : Finsupp.single original 2 ≠ (Finsupp.single original 1 : Variable Unit →₀ ℕ) := by
    intro h
    have e := congrArg (fun m : Variable Unit →₀ ℕ => m original) h
    simp at e
  have hcoeff (m : Variable Unit →₀ ℕ) :
      (X original ^ 2 - X original : Polynomial Unit).coeff m =
        (X original ^ 2 : Polynomial Unit).coeff m - (X original : Polynomial Unit).coeff m :=
    map_sub (coeffAddMonoidHom m) _ _
  have hs : (X original ^ 2 - X original : Polynomial Unit).support =
      {Finsupp.single original 2, Finsupp.single original 1} := by
    ext m
    simp only [mem_support_iff, hcoeff, coeff_X_pow, coeff_X,
      Finset.mem_insert, Finset.mem_singleton]
    rw [show (m = Finsupp.single original 2) ↔ _ from eq_comm,
      show (m = Finsupp.single original 1) ↔ _ from eq_comm]
    by_cases h₂ : Finsupp.single original 2 = m
    · have h₁ : Finsupp.single original 1 ≠ m := fun h => hd (h₂.trans h.symm)
      simp [h₂, h₁]
    · by_cases h₁ : Finsupp.single original 1 = m <;> simp [h₂, h₁]
  simp [Proof.polynomialSize, hs, hd, Finsupp.sum_single_index]

example : Proof.polynomialSize (X original ^ 2 - X original : Polynomial Unit) = 5 :=
  quadratic_size

-- Charge all written lines, even when the final line is not the largest one.
private def sizeProof : Proof Unit := #[
  ⟨1, .axiom .one⟩,
  ⟨X original ^ 2 - X original, .axiom (.boolean original false)⟩,
  ⟨X original, .axiom (.lower original)⟩]

example : sizeProof.symbolSize = 8 := by
  have hc : Proof.polynomialSize (1 : Polynomial Unit) = 1 := by
    simp [Proof.polynomialSize]
  have hx : Proof.polynomialSize (X original : Polynomial Unit) = 2 := by
    simp [Proof.polynomialSize, support_X, Finsupp.sum_single_index]
  change 0 + Proof.polynomialSize (1 : Polynomial Unit) +
    Proof.polynomialSize (X original ^ 2 - X original : Polynomial Unit) +
    Proof.polynomialSize (X original : Polynomial Unit) = 8
  rw [hc, quadratic_size, hx]

end

end Cslib.Logic.LovaszSchrijver
