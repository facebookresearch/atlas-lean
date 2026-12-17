/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SuccessiveCancellationSource
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Tests for successive cancellation source decompression -/

namespace InformationTheory.SuccessiveCancellationSourceTests

open SuccessiveCancellationSource
open scoped ENNReal

-- A first prediction of false followed by a copy of the first decision. For true word 11,
-- the second guess is correct on the true prefix but wrong on the reconstructed prefix.
private def copyFirst (i : Fin 2) (v : Fin i.val → Bool) : Bool :=
  if h : 0 < i.val then v ⟨0,h⟩ else false

example : let v := reconstruct (∅ : Finset (Fin 2)) copyFirst (fun _ ↦ true)
    v 0 = false ∧ v 1 = false ∧ copyFirst 1 (priorBits 1 (fun _ ↦ true)) = true := by
  dsimp only
  have h0 : reconstruct (∅ : Finset (Fin 2)) copyFirst (fun _ ↦ true) 0 = false := by
    rw [reconstruct.eq_1]; simp [copyFirst]
  refine ⟨h0, ?_, by simp [copyFirst, priorBits]⟩
  rw [reconstruct.eq_1]
  simpa [copyFirst] using h0

-- Supplying the first bit prevents the propagated error.
example : reconstruct ({0} : Finset (Fin 2)) copyFirst (fun _ ↦ true) 1 = true := by
  rw [reconstruct.eq_1]
  simp [copyFirst]
  rw [reconstruct.eq_1]; simp

-- Instantiate the probability theorem for an actual binary product PMF and an arbitrary
-- invertible binary linear transform, rather than assuming independence after transformation.
private noncomputable def productBits (n : ℕ) (r : PMF (ZMod 2)) : PMF (Fin n → ZMod 2) :=
  PMF.ofFintype (fun w ↦ ∏ i, r (w i)) (by
    rw [← Fintype.prod_sum (fun (_ : Fin n) b ↦ r b)]
    have hr : ∑ b, r b = 1 := by simpa only [tsum_fintype] using r.tsum_coe
    simp [hr])

example {n : ℕ} (r : PMF (ZMod 2)) (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (S : Finset (Fin n)) {τ : ℝ} (hτ : 0 ≤ τ) :
    let p := productBits n r
    let e := A.toEquiv.trans (Equiv.piCongrRight (fun _ ↦ finTwoEquiv))
    (∀ i ∉ S, finiteConditionalEntropy (bitLaw p e i) ≤ τ) →
      p.toOuterMeasure {z | decompress p e S (fun i ↦ e z i) ≠ z} ≤ ENNReal.ofReal (n * τ) := by
  intro p e h
  exact (failure_le_entropy p e S).2 τ hτ h

end InformationTheory.SuccessiveCancellationSourceTests
