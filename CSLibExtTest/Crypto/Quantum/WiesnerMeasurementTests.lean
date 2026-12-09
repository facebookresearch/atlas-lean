/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Quantum.WiesnerMeasurement

/-! # Regression tests for Wiesner verification as a qubit-wise measurement -/

open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace MState

namespace Cslib.Crypto.Wiesner

-- For every basis string `θ` and state `ρ`, the overlaps of `ρ` with the states `|y⟩_θ` sum to
-- `1`: they are the outcome probabilities of the measurement that the theorem gives.
example {n : ℕ} (θ : Fin n → Qubit) (ρ : MState (Fin n → Qubit)) :
    ∑ y, (⟪noteState y θ, ρ⟫_Prob : ℝ) = 1 := by
  obtain ⟨⟨Λ, hΛ, -⟩, -⟩ := verifyProb_doubleAcceptProb_eq_measure
    (fun _ : Unit ↦ none) () rfl 0 θ
  have h (y : Fin n → Qubit) : (⟪noteState y θ, ρ⟫_Prob : ℝ) = Λ.measure ρ y := by
    rw [MState.val_inner, ← hΛ]
    rfl
  simp_rw [h]
  exact (Λ.measure ρ).normalized

-- On an attack whose output is a product state, the two registers pass verification
-- independently: the effect of the two-register measurement is a tensor product.
example {n : ℕ} (x θ : Fin n → Qubit) (σ₁ σ₂ : MState (Fin n → Qubit)) :
    let note := (issue (fun _ : Unit ↦ none) () rfl).var (x, θ)
    (doubleAcceptProb note.1 () (CPTPMap.replacement (σ₁ ⊗ᴹ σ₂)) : ℝ) =
      verifyProb note.1 () σ₁ * verifyProb note.1 () σ₂ := by
  intro note
  obtain ⟨⟨Λ, hΛ, hv⟩, ⟨Λ₂, hΛ₂, hd⟩⟩ := verifyProb_doubleAcceptProb_eq_measure
    (fun _ : Unit ↦ none) () rfl x θ
  rw [hd, hv, hv, CPTPMap.replacement_apply]
  change ⟪Λ₂.mats (x, x), (σ₁ ⊗ᴹ σ₂).M⟫ = ⟪Λ.mats x, σ₁.M⟫ * ⟪Λ.mats x, σ₂.M⟫
  rw [hΛ₂, hΛ, ← MState.val_inner, ← MState.val_inner, ← MState.val_inner,
    MState.prod_inner_prod, Prob.coe_mul]

private abbrev BitString := Fin 1 → Qubit

private def bit (b : Qubit) : BitString := fun _ ↦ b

private theorem inner_pure_basis {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (v : d) : (⟪ρ, MState.pure (Ket.basis v)⟫_Prob : ℝ) = (ρ.m v v).re := by
  have hv : (MState.pure (Ket.basis v)).m = Matrix.single v v (1 : ℂ) := by
    ext i j
    by_cases hi : v = i <;> by_cases hj : v = j <;>
      simp [MState.pure_apply, Ket.basis, Ket.apply, Matrix.single_apply, hi, hj]
  rw [MState.val_inner, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
    MState.mat_M, MState.mat_M, hv, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

-- With the Hadamard basis recorded, the measurement gives either outcome on `|0⟩` with
-- probability `1/2`: it measures in the rotated basis, not in the computational one.
example (y : BitString) :
    let Λ := (verifyProb_doubleAcceptProb_eq_measure (fun _ : Unit ↦ none) () rfl (bit 0)
      (bit 1)).1.choose
    (Λ.measure (MState.pure (Ket.basis (bit 0))) y : ℝ) = 1 / 2 := by
  intro Λ
  have hΛ := (verifyProb_doubleAcceptProb_eq_measure (fun _ : Unit ↦ none) () rfl (bit 0)
    (bit 1)).1.choose_spec.1 y
  change ⟪Λ.mats y, _⟫ = _
  rw [hΛ, ← MState.val_inner, inner_pure_basis, noteState_apply, Fin.prod_univ_one]
  have hs : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hH (c : Qubit) : (↑Qubit.H : Matrix Qubit Qubit ℂ) 0 c = Real.sqrt (1 / 2) • (1 : ℂ) := by
    fin_cases c <;> rfl
  change ((↑Qubit.H : Matrix Qubit Qubit ℂ) 0 (y 0) *
    conj ((↑Qubit.H : Matrix Qubit Qubit ℂ) 0 (y 0))).re = _
  simp only [hH, Complex.real_smul, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, hs,
    Complex.ofReal_re]

end Cslib.Crypto.Wiesner
