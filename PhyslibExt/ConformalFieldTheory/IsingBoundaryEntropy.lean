/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Ising Cardy boundary coefficients and boundary entropy

## i. Overview

The critical Ising model has three primary labels, ordered as identity, energy and spin.
We prescribe its real modular S matrix and form the Cardy boundary coefficients
`S[a,i] / sqrt(S[0,i])`. The three boundary conditions are fixed positive, fixed negative
and free, with primary labels identity, energy and spin respectively.

The annulus expressions in this module are finite linear combinations of arbitrary real
character values. They express the algebraic Cardy consistency calculation, without a
construction of characters, Ishibashi states, a Hilbert-space trace or a lattice scaling limit.
Boundary entropy is the logarithm of the vacuum coefficient of the prescribed Cardy data.

## ii. Key results

- `sMatrix` : the explicit three-primary Ising modular matrix
- `cardyCoefficient` : normalized boundary coefficients
- `closedAnnulus` and `openAnnulus` : finite closed- and open-channel expressions
- `boundaryG` and `boundaryEntropy` : vacuum coefficients and their logarithms

## iii. Table of contents

- A. Ising modular and boundary data
- B. Finite annulus expressions and entropy

## iv. References

- [J. Cardy, *Boundary Conformal Field Theory*
  ((39)–(48), pp.12–13; (50)–(51), p.14)][cardy2004boundary-v2]
- [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
  (§4.3, (52), p.13)][konechny2004isingboundary-v1]
-/

@[expose] public section

open scoped BigOperators

namespace ConformalFieldTheory.IsingBoundary

/-! ## A. Ising modular and boundary data -/

/-- Ising primary indices: `0` is identity, `1` energy and `2` spin. -/
abbrev Primary := Fin 3

/-- The three Cardy boundary conditions of the critical Ising model. -/
inductive BoundaryCondition
  | fixedPlus
  | fixedMinus
  | free
  deriving DecidableEq

/-- The primary labeling a Cardy boundary: identity for fixed positive, energy for fixed
negative, and spin for free. Konechny identifies the free/fixed entropy normalization.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
def boundaryLabel : BoundaryCondition → Primary
  | .fixedPlus => 0
  | .fixedMinus => 1
  | .free => 2

/-- The real Ising modular S matrix, in identity/energy/spin order.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((42), p.13)][cardy2004boundary-v2]. -/
noncomputable def sMatrix : Primary → Primary → ℝ :=
  !![1 / 2, 1 / 2, 1 / Real.sqrt 2;
     1 / 2, 1 / 2, -(1 / Real.sqrt 2);
     1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]

/-- Cardy's normalized boundary coefficients `S[a,i] / sqrt(S[0,i])`.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((39)–(40), p.12)][cardy2004boundary-v2]. -/
noncomputable def cardyCoefficient (a : BoundaryCondition) (i : Primary) : ℝ :=
  sMatrix (boundaryLabel a) i / Real.sqrt (sMatrix 0 i)

/-- The explicit Ising fusion multiplicity in identity/energy/spin order.
These are prescribed finite data; the annulus calculation will check their compatibility
with the prescribed modular matrix.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((46)–(48), p.13)][cardy2004boundary-v2]. -/
def fusionMultiplicity (a b k : Primary) : ℕ :=
  if a = 0 then if b = k then 1 else 0
  else if b = 0 then if a = k then 1 else 0
  else if a = 1 ∧ b = 1 then if k = 0 then 1 else 0
  else if a = 2 ∧ b = 2 then if k = 2 then 0 else 1
  else if k = 2 then 1 else 0

/-! ## B. Finite annulus expressions and entropy -/

/-- The closed-channel annulus expression after applying S to arbitrary character values. -/
noncomputable def closedAnnulus (a b : BoundaryCondition) (χ : Primary → ℝ) : ℝ :=
  ∑ i, cardyCoefficient a i * cardyCoefficient b i * (∑ k, sMatrix i k * χ k)

/-- The open-channel annulus expression using the prescribed integer fusion multiplicities. -/
noncomputable def openAnnulus (a b : BoundaryCondition) (χ : Primary → ℝ) : ℝ :=
  ∑ k, (fusionMultiplicity (boundaryLabel a) (boundaryLabel b) k : ℝ) * χ k

/-- The boundary g factor: the vacuum coefficient of the prescribed Cardy boundary data.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((50)–(51), p.14)][cardy2004boundary-v2]. -/
noncomputable def boundaryG (a : BoundaryCondition) : ℝ := cardyCoefficient a 0

/-- Boundary entropy, the logarithm of the vacuum coefficient of the Cardy boundary data.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((51), p.14)][cardy2004boundary-v2]. -/
noncomputable def boundaryEntropy (a : BoundaryCondition) : ℝ := Real.log (boundaryG a)

end ConformalFieldTheory.IsingBoundary
