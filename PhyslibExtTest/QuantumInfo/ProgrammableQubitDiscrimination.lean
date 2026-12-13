/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ProgrammableQubitDiscrimination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section
open ProgrammableQubit Matrix Complex MeasureTheory Finset
open scoped Matrix ComplexConjugate

namespace ProgrammableQubitExamples

/-- A second program having genuinely imaginary overlap $3i/5$ with the first basis ket. -/
private def tilted : Ket Qubit := ⟨![(3/5 : ℂ)*I, 4/5], by
  norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]⟩

-- The conditional probability is not the all-program average and uses the overlap magnitude.
example : response singletPOVM 0 (Ket.basis 0) tilted (Ket.basis 0) = 16/75 ∧
    response singletPOVM 1 (Ket.basis 0) tilted tilted = 16/75 := by
  have h : Braket.dot (Ket.basis 0 : Ket Qubit) tilted = (3/5 : ℂ)*I := by
    change ∑ i, star ((Ket.basis 0 : Ket Qubit) i) * tilted i = _
    norm_num [Fin.sum_univ_two, Ket.basis, tilted, Ket.apply]
  have hs := (singlet_success (Ket.basis 0) tilted).2; norm_num [h] at hs; exact hs

-- In the two distinct singlet pairs the signed coherences sit at different matrix positions.
example : (singletPOVM.mats 0).mat (0,0,1) (0,1,0) = -(1/3 : ℂ) ∧
    (singletPOVM.mats 1).mat (0,0,1) (1,0,0) = -(1/3 : ℂ) ∧
    (singletPOVM.mats 1).mat (0,0,1) (0,1,0) = 0 := by
  norm_num [singletPOVM, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    Complex.star_def]

-- On identical program rays the actual inconclusive effect has probability one.
example (p : Ket Qubit) : response singletPOVM 2 p p p = 1 := by
  have hv := (singlet_success p p).1
  have h0 := hv.1 p p; have h1 := hv.2 p p
  have h := (singletPOVM.measure (MState.pure (p ⊗ᵠ (p ⊗ᵠ p)))).normalized
  change (∑ j : Fin 3, response singletPOVM j p p p) = 1 at h
  simpa only [Fin.sum_univ_three, h0, h1, zero_add] using h

-- The integral of an actual non-diagonal rank-one projector with imaginary off-diagonal entries.
example : letI : MeasurableSpace (Matrix.unitaryGroup Qubit ℂ) := borel _
    (∫ u, star ((programKet u : Qubit → ℂ)) ⬝ᵥ
      ((!![1/2, -I/2; I/2, 1/2] : Matrix Qubit Qubit ℂ) *ᵥ (programKet u : Qubit → ℂ))
      ∂programHaar) = 1/2 := by
  rw [haar_first_moment]; norm_num [Matrix.trace, Fin.sum_univ_two]

/-- An asymmetric device: merge all second-match outcomes into the failure flag. -/
private def oneSided : POVM (Fin 3) (Qubit × Qubit × Qubit) where
  mats := ![singletPOVM.mats 0, 0, singletPOVM.mats 1 + singletPOVM.mats 2]
  nonneg i := by
    fin_cases i
    · exact singletPOVM.nonneg 0
    · exact le_rfl
    · exact add_nonneg (singletPOVM.nonneg 1) (singletPOVM.nonneg 2)
  normalized := by
    have h := singletPOVM.normalized; rw [Fin.sum_univ_three] at h ⊢; simpa [← add_assoc] using h

-- The allowed measurement class does not require label symmetry or conclusive outcomes to
-- have equal weights. This device is still universally unambiguous although label B never wins.
example : IsUnambiguous oneSided ∧ ∀ p q : Ket Qubit, response oneSided 1 p q q = 0 := by
  have z (p q r : Ket Qubit) : response oneSided 1 p q r = 0 := by
    change inner ℝ (0 : HermitianMat (Qubit × Qubit × Qubit) ℂ)
      (MState.pure (p ⊗ᵠ (q ⊗ᵠ r))).M = 0; simp
  refine ⟨⟨fun p q ↦ ?_, fun p q ↦ z p q p⟩, fun p q ↦ z p q q⟩
  exact (singlet_success p q).1.1 p q

end ProgrammableQubitExamples
