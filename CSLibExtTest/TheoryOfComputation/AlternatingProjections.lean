/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.AlternatingProjections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-round alternating projection distributions

`CSLibExtTest.TheoryOfComputation.AlternatingProjections.endpoint_probabilities`
checks both endpoint probabilities, and
`CSLibExtTest.TheoryOfComputation.AlternatingProjections.interior_probabilities`
checks two distinct interior probabilities. Both use a unit witness with two
nonzero spectral weights and check every possible number of agreements in two rounds.
`CSLibExtTest.TheoryOfComputation.AlternatingProjections.identity_probabilities`
instantiates the endpoint corollary on the identity circuit with one witness qubit
and one all-zero ancilla qubit. The interior test uses an explicit rational
two-qubit unitary with acceptance eigenvalues `16 / 25` and `9 / 25`.
-/

namespace CSLibExtTest.TheoryOfComputation.AlternatingProjections

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.QMA.AlternatingProjectionsWanted
open scoped BigOperators Matrix

private def basis (j : Fin (2 ^ 1)) : Fin (2 ^ 1) → ℂ := Pi.single j 1

private noncomputable def witness : Fin (2 ^ 1) → ℂ :=
  ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)]

private theorem basis_orthonormal (i j : Fin (2 ^ 1)) :
    star (basis i) ⬝ᵥ basis j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [basis, Pi.star_apply, Pi.single_apply, dotProduct]

private theorem witness_unit : sqNorm witness = 1 := by
  change (∑ s : Fin 2, ((starRingEnd ℂ (witness s)) * witness s).re) = 1
  rw [Fin.sum_univ_two]
  norm_num [witness, Complex.mul_re, map_ofNat]

private theorem witness_weight (j : Fin (2 ^ 1)) :
    Complex.normSq (star witness ⬝ᵥ basis j) =
      if j = 0 then (9 / 25 : ℝ) else 16 / 25 := by
  fin_cases j <;> norm_num [witness, basis, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Pi.single_apply, Complex.normSq_apply]

private theorem diagonal_spectral (p₀ p₁ : ℝ) :
    Matrix.diagonal ![(p₀ : ℂ), (p₁ : ℂ)] =
      ∑ j : Fin (2 ^ 1), ((![p₀, p₁] j : ℝ) : ℂ) •
        Matrix.vecMulVec (basis j) (star (basis j)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis, Matrix.vecMulVec,
      Pi.star_apply, Pi.single_apply]

private noncomputable def agreementProbability (x : List Bool) (a : ℕ)
    (gs : List QGate) (k : ℕ) : ℝ :=
  ∑ y ∈ Finset.univ.filter
      (fun y : Fin 4 → Bool => altMeasAgreements (List.ofFn y) = k),
    altMeasProb (altMeasProjAcc x 1 a gs) (altMeasProjAnc x 1 a)
      (initState x 1 a witness) 4 y

private theorem two_rounds_formula (x : List Bool) (a : ℕ) (gs : List QGate)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + 1 + a) g)
    (p₀ p₁ : ℝ)
    (hQ : acceptOp x 1 a gs = Matrix.diagonal ![(p₀ : ℂ), (p₁ : ℂ)])
    (k : ℕ) : agreementProbability x a gs k =
      9 / 25 * ((Nat.choose 3 k : ℝ) * p₀ ^ k * (1 - p₀) ^ (3 - k)) +
      16 / 25 * ((Nat.choose 3 k : ℝ) * p₁ ^ k * (1 - p₁) ^ (3 - k)) := by
  have h := (alternating_projections_acceptance_mixture x 1 a 2 gs (by decide)
    hgs ![p₀, p₁] basis basis_orthonormal (hQ.trans (diagonal_spectral p₀ p₁))).2
    witness witness_unit k
  simp only [witness_weight] at h
  simpa [agreementProbability, Fin.sum_univ_two] using h

private theorem identity_acceptance :
    acceptOp [] 1 1 [] = Matrix.diagonal ![(0 : ℂ), 1] := by
  simp only [acceptOp, circuitMatrix, List.foldl_nil, Matrix.one_mul]
  ext i j
  change (∑ s : Fin 4, (∑ t : Fin 4,
      star (witnessEmbedding [] 1 1 t i) * acceptProjector 2 t s) *
        witnessEmbedding [] 1 1 s j) = Matrix.diagonal ![(0 : ℂ), 1] i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessEmbedding, acceptProjector, tensorProd, basisState,
      zeroState, qBit, qNumOf, Matrix.diagonal_apply, Pi.single_apply, Fin.sum_univ_four]

private theorem endpoint_probabilities (x : List Bool) (a : ℕ) (gs : List QGate)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + 1 + a) g)
    (hQ : acceptOp x 1 a gs = Matrix.diagonal ![(0 : ℂ), 1]) :
    agreementProbability x a gs 0 = 9 / 25 ∧
      agreementProbability x a gs 1 = 0 ∧
      agreementProbability x a gs 2 = 0 ∧
      agreementProbability x a gs 3 = 16 / 25 ∧
      agreementProbability x a gs 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [two_rounds_formula x a gs hgs 0 1 hQ]

private theorem identity_probabilities :
    agreementProbability [] 1 [] 0 = 9 / 25 ∧
      agreementProbability [] 1 [] 1 = 0 ∧
      agreementProbability [] 1 [] 2 = 0 ∧
      agreementProbability [] 1 [] 3 = 16 / 25 ∧
      agreementProbability [] 1 [] 4 = 0 := by
  exact endpoint_probabilities [] 1 [] (by simp) identity_acceptance

private def realEntry (negative : Bool) (numerator : ℕ) : RatEnc × RatEnc :=
  ((negative, numerator, 5), (false, 0, 1))

private def interiorGate : QGate :=
  (0, 1, [realEntry false 3, realEntry false 0, realEntry false 0, realEntry true 4,
    realEntry false 0, realEntry false 3, realEntry true 4, realEntry false 0,
    realEntry false 0, realEntry false 4, realEntry false 3, realEntry false 0,
    realEntry false 4, realEntry false 0, realEntry false 0, realEntry false 3])

private theorem interior_wellFormed : QGateWellFormed 2 interiorGate := by
  refine ⟨by decide, by decide, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [interiorGate, realEntry, Matrix.mul_apply, Matrix.star_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      matrixOfEntries, qIdx2, toComplex, toRat, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]

private theorem interior_acceptance :
    acceptOp [] 1 1 [interiorGate] =
      Matrix.diagonal ![((16 / 25 : ℝ) : ℂ), ((9 / 25 : ℝ) : ℂ)] := by
  simp only [acceptOp, circuitMatrix, List.foldl_cons, List.foldl_nil, Matrix.mul_one]
  ext i j
  change (∑ s : Fin 4, (∑ t : Fin 4,
      star (∑ u : Fin 4, gateMatrix 2 interiorGate t u * witnessEmbedding [] 1 1 u i) *
        acceptProjector 2 t s) *
      (∑ u : Fin 4, gateMatrix 2 interiorGate s u * witnessEmbedding [] 1 1 u j)) =
    Matrix.diagonal ![((16 / 25 : ℝ) : ℂ), ((9 / 25 : ℝ) : ℂ)] i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessEmbedding, acceptProjector, tensorProd, basisState,
      zeroState, qBit, qNumOf, Matrix.diagonal_apply, Pi.single_apply,
      Fin.sum_univ_four, gateMatrix, interiorGate, realEntry, matrixOfEntries,
      qIdx2, toComplex, toRat, Fin.forall_fin_two, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]

private theorem interior_probabilities :
    agreementProbability [] 1 [interiorGate] 0 = 72097 / 390625 ∧
      agreementProbability [] 1 [interiorGate] 1 = 145584 / 390625 ∧
      agreementProbability [] 1 [interiorGate] 2 = 124416 / 390625 ∧
      agreementProbability [] 1 [interiorGate] 3 = 48528 / 390625 ∧
      agreementProbability [] 1 [interiorGate] 4 = 0 := by
  have hgs : ∀ g ∈ [interiorGate], QGateWellFormed 2 g := by
    simpa using interior_wellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [two_rounds_formula [] 1 [interiorGate] hgs (16 / 25) (9 / 25)
      interior_acceptance]

end CSLibExtTest.TheoryOfComputation.AlternatingProjections
