/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SheraliAdams
import Mathlib.Algebra.MvPolynomial.CommRing

open MvPolynomial Cslib.Logic.SheraliAdams

private abbrev P := MvPolynomial Unit ℝ
private noncomputable abbrev x : P := X ()
private noncomputable def pos : Term Unit := ⟨1, 1, by norm_num, {()}, 0⟩
private noncomputable def neg : Term Unit := ⟨1, 1, by norm_num, 0, {()}⟩
private noncomputable def repeatNeg : Term Unit := ⟨1, 1, by norm_num, 0, {(), ()}⟩

-- Combining the opposite literals gives exactly `1` as a polynomial, not merely on the cube.
example : IsDerivation (∅ : Set P) [pos, neg] 1 0 := by
  simp [IsDerivation, Term.Admissible, Term.polynomial, pos, neg]

-- A repeated factor is counted twice; the two factors are not made squarefree in the identity.
example : degree [repeatNeg] = 2 := by simp [degree, Term.degree, repeatNeg]
example : repeatNeg.polynomial = (1 - x) ^ 2 := by
  simp [Term.polynomial, repeatNeg, x, pow_two]

-- `x ≥ 1` together with `-x ≥ 0` has a two-term refutation.
private noncomputable def noPair : List (Term Unit) :=
  [⟨x - 1, 1, by norm_num, 0, 0⟩, ⟨-x, 1, by norm_num, 0, 0⟩]

example : IsRefutation ({x - 1, -x} : Set P) noPair := by
  simp [IsRefutation, IsDerivation, Term.Admissible, Term.polynomial, noPair]
  abel

-- Boolean equations are allowed with either sign. The lower threshold is part of the identity.
private noncomputable def negBool : Term Unit := ⟨-booleanAxiom ℝ (), 1, by norm_num, 0, 0⟩
example : IsDerivation (∅ : Set P) [negBool] (1 - booleanAxiom ℝ ()) 1 := by
  constructor
  · simp [negBool, Term.Admissible]
  · simp [negBool, Term.polynomial]

-- Opposite constant summands cancel in the conclusion, but still count twice toward size.
private noncomputable def cancel : List (Term Unit) :=
  [⟨1, 1, by norm_num, 0, 0⟩, ⟨-1, 1, by norm_num, 0, 0⟩]
example : IsDerivation ({-1} : Set P) cancel 0 0 := by
  simp [IsDerivation, Term.Admissible, Term.polynomial, cancel]
example : monomialSize cancel = 2 := by
  simp [monomialSize, Term.polynomial, cancel, support_one]

-- The empty set of assumptions cannot certify `x ≥ 1`: choose the false assignment.
example (ts : List (Term Unit)) : ¬ IsDerivation (∅ : Set P) ts x 1 := by
  intro h
  have e := h.sound (fun _ ↦ false) (by simp)
  norm_num [x, bit] at e
