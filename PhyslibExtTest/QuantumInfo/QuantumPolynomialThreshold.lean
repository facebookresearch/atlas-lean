/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QuantumPolynomialThreshold
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open PolynomialThreshold Matrix Complex Finset
open scoped Matrix ComplexConjugate

namespace PolynomialThresholdExamples

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Use all field elements as evaluation points, including zero. -/
private def points (q : ℕ) [NeZero q] : Fin q ↪ ZMod q := (ZMod.finEquiv q).toEquiv.toEmbedding

/-- The first and third physical qutrits are authorized; the middle one is untouched. -/
private def outerTwo : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
  (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).trans (Equiv.swap 1 2)

-- The word (0,1,2) occurs in secret column one, not column two. Its first share is zero.
example : encodingMatrix 1 (points 3) ![0, 1, 2] 1 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) ∧
    encodingMatrix 1 (points 3) ![0, 1, 2] 2 = 0 := by
  have yes : ∃ c : Fin 1 → ZMod 3, ∀ i : Fin 3, ![0, 1, 2] i = value 1 c (points 3 i) := by
    exact ⟨fun _ ↦ 0, by decide⟩
  have no : ¬ ∃ c : Fin 1 → ZMod 3, ∀ i : Fin 3, ![0, 1, 2] i = value 2 c (points 3 i) := by
    decide
  simp [encodingMatrix, yes, no, ZMod.card]

-- The non-prefix decoder inverts u=(2,0) to give the secret slope 2, and reconstructs
-- workspace label 1, the value at the middle point of p(t)=2+2t over the three-element field.
example : decodeLabels (points 3) outerTwo ![2, 0] = (2, ![1]) := by
  have h := decode_evaluations (points 3) outerTwo (2 : ZMod 3) (fun _ ↦ 2)
  have ha : (fun i ↦ value (2 : ZMod 3) (fun _ : Fin 1 ↦ 2)
    (points 3 (outerTwo (.inl i)))) = ![2, 0] := by decide
  have hb : (fun i ↦ value (2 : ZMod 3) (fun _ : Fin 1 ↦ 2)
    (points 3 (outerTwo (.inr i)))) = ![1] := by decide
  simpa only [ha, hb] using h

/-- Joint amplitudes of a normalized reference–secret superposition with relative phase i. -/
private def phaseInput (z : Fin 2 × ZMod 3) : ℂ :=
  if z = (0, 0) then 3/5 else if z = (1, 1) then 4 * Complex.I / 5 else 0

-- The imaginary amplitude survives decoding; a classical reconstruction would not check this.
example : (∑ u, decoderMatrix (points 3) outerTwo (1, ![2]) u *
      encode 1 (points 3) phaseInput 1 (assemble outerTwo u ![2])) =
    (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (4 * Complex.I / 5) := by
  simpa [phaseInput, Fintype.card_fun, ZMod.card] using
    coherent_recovery (points 3) outerTwo phaseInput 1 1 ![2] ![2]

-- A secret off-diagonal matrix unit, even with a reference off-diagonal, gives zero on
-- the single retained qutrit: equality of classical output distributions alone would not imply it.
example (z z' : Fin 1 → ZMod 3) :
    let ρ : Matrix (Fin 2 × ZMod 3) (Fin 2 × ZMod 3) ℂ := Matrix.single (0, 0) (1, 1) Complex.I
    marginal outerTwo (encodedDensity 1 (points 3) ρ) (0, z) (1, z') = 0 := by
  intro ρ
  rw [coalition_secrecy (m := 1) (j := 0) (points 3) outerTwo ρ]
  have hz : (∑ s, ρ (0, s) (1, s)) = 0 := by
    apply Finset.sum_eq_zero; intro s _; by_cases h : s = 0 <;> simp [ρ, Matrix.single, h, eq_comm]
  simp [hz]

-- Five ququints, threshold three: a single retained share is smaller than the maximal
-- unauthorized pair. Its diagonal density is 1/5, not the 1/25 of the two-share marginal.
example (z : Fin 1 → ZMod 5) :
    let e : Fin 4 ⊕ Fin 1 ≃ Fin 5 := finSumFinEquiv
    let ρ : Matrix (Unit × ZMod 5) (Unit × ZMod 5) ℂ := Matrix.single ((), 2) ((), 2) 1
    marginal e (encodedDensity 2 (points 5) ρ) ((), z) ((), z) = 1/5 := by
  intro e ρ; rw [coalition_secrecy (m := 1) (j := 1) (points 5) e ρ]
  simp [ρ, Matrix.single, ZMod.card, eq_comm]

end PolynomialThresholdExamples
