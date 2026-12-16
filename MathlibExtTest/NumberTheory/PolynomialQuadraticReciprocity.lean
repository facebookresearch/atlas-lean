/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialQuadraticReciprocity
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial

private noncomputable abbrev P := (X : (ZMod 3)[X])
private noncomputable abbrev Q := X - C (1 : ZMod 3)

private instance : Fact (Irreducible P) := ⟨irreducible_X⟩
private instance : Fact (Irreducible Q) := ⟨irreducible_X_sub_C _⟩

private theorem char_ne_two : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide

-- The two odd degrees give a minus sign over the field with three elements.
example : legendreSymbol P Q = - legendreSymbol Q P := by
  have hPQ : P ≠ Q := by
    intro h
    have := congrArg (eval 0) h
    simp [P, Q] at this
  have hQ : Q.natDegree = 1 := natDegree_X_sub_C _
  have h := legendreSymbol_quadratic_reciprocity (π := P) (ρ := Q) char_ne_two
    monic_X (monic_X_sub_C _) hPQ
  rw [hQ, show P.natDegree = 1 from natDegree_X, ZMod.card] at h
  simpa using h

-- Euler's congruence also covers residue zero, not only units.
example : (legendreSymbol P P : AdjoinRoot P) = 0 := by
  rw [← pow_mk_eq_legendreSymbol char_ne_two]
  simp [P, ZMod.card]
