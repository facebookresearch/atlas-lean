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

Finite Ising modular data determine Cardy multiplicities, annulus agreement and boundary entropy.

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
- `closedAnnulus_eq_openAnnulus` : exact finite Cardy consistency for all character values
- `verlinde_formula` : the explicit nonnegative integer fusion table from the finite S sum
- `boundaryG_fixedPlus`, `boundaryG_fixedMinus`, `boundaryG_free` : derived vacuum g factors
- `boundaryEntropy_gap` : the free/fixed entropy gap `log 2 / 2`

## iii. Table of contents

- A. Ising modular and boundary data
- B. Finite annulus expressions and entropy
- C. Modular and Cardy consistency
- D. Vacuum g factors and entropy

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
negative, and spin for free. This assignment is derived here: the spin label alone has vacuum
coefficient one, matching Konechny's free boundary entropy zero. Assigning the identity label
to the fixed positive sign is a convention. This differs from the boundary-condition reading
on Cardy's p.14; his displayed states supply the coefficients.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((43)–(45), pp.13–14)][cardy2004boundary-v2];
[A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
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

/-! ## C. Modular and Cardy consistency -/

lemma sMatrix_symm (a b : Primary) : sMatrix a b = sMatrix b a := by
  fin_cases a <;> fin_cases b <;> rfl

lemma sMatrix_vacuum_pos (i : Primary) : 0 < sMatrix 0 i := by
  fin_cases i <;> norm_num [sMatrix]

/-- The Ising S matrix displayed by Cardy squares to the identity (derived here).

Source: [J. Cardy, *Boundary Conformal Field Theory*
((42), p.13)][cardy2004boundary-v2]. -/
theorem sMatrix_involution (a b : Primary) :
    (∑ i, sMatrix a i * sMatrix i b) = if a = b then 1 else 0 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  fin_cases a <;> fin_cases b <;> norm_num [sMatrix, Fin.sum_univ_three] <;>
    field_simp [hn] <;> nlinarith

/-- The finite Verlinde sum of the prescribed Ising matrix gives the explicit integer fusion
multiplicities, including spin × spin = identity + energy.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((41)–(48), pp.12–13)][cardy2004boundary-v2]. -/
theorem verlinde_formula (a b k : Primary) :
    (∑ i, sMatrix a i * sMatrix b i * sMatrix k i / sMatrix 0 i) =
      (fusionMultiplicity a b k : ℝ) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    norm_num [sMatrix, fusionMultiplicity, Fin.sum_univ_three] <;>
    field_simp [hn] <;> nlinarith

lemma cardyCoefficient_mul (a b : BoundaryCondition) (i : Primary) :
    cardyCoefficient a i * cardyCoefficient b i =
      sMatrix (boundaryLabel a) i * sMatrix (boundaryLabel b) i / sMatrix 0 i := by
  unfold cardyCoefficient
  rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt (sMatrix_vacuum_pos i))]

/-- Cardy's normalized coefficients satisfy the finite annulus multiplicity condition.
The conclusion checks the actual square-root normalization against the integer fusion table.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((37)–(48), pp.12–13)][cardy2004boundary-v2]. -/
theorem cardy_consistency (a b : BoundaryCondition) (k : Primary) :
    (∑ i, cardyCoefficient a i * cardyCoefficient b i * sMatrix i k) =
      (fusionMultiplicity (boundaryLabel a) (boundaryLabel b) k : ℝ) := by
  simp_rw [cardyCoefficient_mul]
  calc
    _ = ∑ i, sMatrix (boundaryLabel a) i * sMatrix (boundaryLabel b) i *
        sMatrix k i / sMatrix 0 i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sMatrix_symm i k]
      ring
    _ = _ := verlinde_formula _ _ _

/-- The finite closed-channel and open-channel annulus expressions agree for all real
character values. This is an algebraic identity for the prescribed data, not a trace construction.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((37)–(48), pp.12–13)][cardy2004boundary-v2]. -/
theorem closedAnnulus_eq_openAnnulus (a b : BoundaryCondition) (χ : Primary → ℝ) :
    closedAnnulus a b χ = openAnnulus a b χ := by
  unfold closedAnnulus openAnnulus
  calc
    _ = ∑ k, (∑ i, cardyCoefficient a i * cardyCoefficient b i * sMatrix i k) * χ k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp_rw [cardy_consistency]

/-! ## D. Vacuum g factors and entropy -/

/-- The fixed positive boundary has vacuum g factor `1 / sqrt 2`.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((43), (50)–(51), pp.13–14)][cardy2004boundary-v2];
[A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
theorem boundaryG_fixedPlus : boundaryG .fixedPlus = 1 / Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  norm_num [boundaryG, cardyCoefficient, boundaryLabel, sMatrix, Real.sqrt_div]
  field_simp [hn]
  nlinarith

/-- The fixed negative boundary has the same vacuum g factor as the fixed positive boundary.
The coefficients come from Cardy's displayed state; its identification with the named
boundary condition is derived here using the `boundaryLabel` convention and Konechny's
free/fixed entropy normalization.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((44), (50)–(51), pp.13–14)][cardy2004boundary-v2];
[A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
theorem boundaryG_fixedMinus : boundaryG .fixedMinus = 1 / Real.sqrt 2 := by
  exact boundaryG_fixedPlus

/-- The free boundary has vacuum g factor one.
The coefficients come from Cardy's displayed state; its identification with the free
boundary condition is derived here using `boundaryLabel` and Konechny's free entropy zero.

Source: [J. Cardy, *Boundary Conformal Field Theory*
((45), (50)–(51), pp.13–14)][cardy2004boundary-v2];
[A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
theorem boundaryG_free : boundaryG .free = 1 := by
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  norm_num [boundaryG, cardyCoefficient, boundaryLabel, sMatrix, Real.sqrt_div, hn]

lemma boundaryG_pos (a : BoundaryCondition) : 0 < boundaryG a := by
  cases a <;> simp only [boundaryG_fixedPlus, boundaryG_fixedMinus, boundaryG_free] <;>
    positivity

/-- The fixed positive boundary entropy is `-log 2 / 2`.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
theorem boundaryEntropy_fixedPlus : boundaryEntropy .fixedPlus = -Real.log 2 / 2 := by
  rw [boundaryEntropy, boundaryG_fixedPlus]
  rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  ring

/-- The fixed negative boundary has the same entropy as the fixed positive boundary.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
theorem boundaryEntropy_fixedMinus : boundaryEntropy .fixedMinus = -Real.log 2 / 2 := by
  rw [boundaryEntropy, boundaryG_fixedMinus, one_div, Real.log_inv,
    Real.log_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  ring

/-- The free boundary entropy is zero.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
theorem boundaryEntropy_free : boundaryEntropy .free = 0 := by
  simp [boundaryEntropy, boundaryG_free]

/-- The free boundary exceeds either fixed boundary in entropy by `log 2 / 2`.
This compares the prescribed Cardy vacuum coefficients, without constructing an RG flow.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
(§4.3, (52), p.13)][konechny2004isingboundary-v1]. -/
theorem boundaryEntropy_gap :
    boundaryEntropy .free - boundaryEntropy .fixedPlus = Real.log 2 / 2 ∧
    boundaryEntropy .free - boundaryEntropy .fixedMinus = Real.log 2 / 2 := by
  rw [boundaryEntropy_free, boundaryEntropy_fixedPlus, boundaryEntropy_fixedMinus]
  constructor <;> ring

end ConformalFieldTheory.IsingBoundary
