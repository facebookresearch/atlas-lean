/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.QFTInexpressibility

/-!
# Tests: Gaussian-rational gates and the quantum Fourier transform
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open scoped Matrix

#print axioms circuitMatrix_apply_mem_adjoin_I
#print axioms exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff
#print axioms circuitAncillaBlock_eq_smul_of_implementsWithAncillas
#print axioms div_mem_adjoin_I_of_circuitAncillaBlock_eq_smul
#print axioms div_mem_adjoin_I_of_atlasImplementable
#print axioms circuitAncillaBlock_ne_smul_controlledR
#print axioms not_atlasImplementable_controlledR
#print axioms circuitAncillaBlock_ne_smul_qftMatrix
#print axioms not_atlasImplementable_qftMatrix
#print axioms gateMatrix_controlledGate_sGate
#print axioms gateMatrix_controlledGate_zGate
#print axioms atlasImplementable_controlledR_iff
#print axioms gateMatrix_embeddedGate_omegaH
#print axioms implementsWithAncillas_embeddedGate_omegaH
#print axioms atlasImplementable_singleQubitGate_hadamard

private theorem q00 : qBit 0 0 = 0 := by decide
private theorem q01 : qBit 0 1 = 1 := by decide
private theorem q02 : qBit 0 2 = 0 := by decide
private theorem q03 : qBit 0 3 = 1 := by decide
private theorem q10 : qBit 1 0 = 0 := by decide
private theorem q11 : qBit 1 1 = 0 := by decide
private theorem q12 : qBit 1 2 = 1 := by decide
private theorem q13 : qBit 1 3 = 1 := by decide
private theorem q20 : qBit 2 0 = 0 := by decide
private theorem q21 : qBit 2 1 = 0 := by decide
private theorem q22 : qBit 2 2 = 0 := by decide
private theorem q23 : qBit 2 3 = 0 := by decide

private theorem phase_one : Complex.exp (2 * Real.pi * Complex.I / 2 ^ 1) = -1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / 2 ^ 1) = Real.pi * Complex.I := by
    field_simp
  rw [h]
  exact Complex.exp_pi_mul_I

private theorem exp_arg_three_eq :
    (2 * Real.pi * Complex.I / 2 ^ 3 : ℂ) = Real.pi / 4 * Complex.I := by
  ring

private theorem omegaH_entry_zero :
    Complex.exp (Real.pi / 4 * Complex.I) * hadamard 0 0 = ⟨1/2, 1/2⟩ := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0)
    omegaH_eq_smul_hadamard
  simp only [complexOfGRatMatrix_omegaH, Matrix.smul_apply, smul_eq_mul] at h
  simpa using h.symm

private theorem hadamard_entry_ne_zero : hadamard 0 0 ≠ 0 := by
  have hpos : (0:ℝ) < 1 / Real.sqrt 2 :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  have hentry : (!![(1:ℂ), 1; 1, -1]) (0 : Fin 2) (0 : Fin 2) = 1 := by simp
  simp only [hadamard, Matrix.smul_apply, smul_eq_mul, hentry, mul_one]
  exact hne

private theorem hadamard_one_one : hadamard 1 1 = -hadamard 0 0 := by
  have e1 : (!![(1:ℂ), 1; 1, -1]) (1 : Fin 2) (1 : Fin 2) = -1 := by simp
  have e0 : (!![(1:ℂ), 1; 1, -1]) (0 : Fin 2) (0 : Fin 2) = 1 := by simp
  simp only [hadamard, Matrix.smul_apply, smul_eq_mul, e1, e0]
  ring

private theorem gauss_entry_mem :
    (⟨1/2, 1/2⟩ : ℂ) ∈ IntermediateField.adjoin ℚ {Complex.I} := by
  have hI : Complex.I ∈ IntermediateField.adjoin ℚ {Complex.I} :=
    IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton_iff.mpr rfl)
  have hhalf : algebraMap ℚ ℂ (1/2 : ℚ)
      ∈ IntermediateField.adjoin ℚ {Complex.I} :=
    IntermediateField.algebraMap_mem _ _
  have hcast : algebraMap ℚ ℂ (1/2 : ℚ) = ((1/2 : ℚ) : ℂ) := by simp
  have heq : (⟨1/2, 1/2⟩ : ℂ) = algebraMap ℚ ℂ (1/2 : ℚ)
      + algebraMap ℚ ℂ (1/2 : ℚ) * Complex.I := by
    rw [hcast]
    apply Complex.ext <;> simp
  rw [heq]
  exact add_mem hhalf (mul_mem hhalf hI)

/-- At `k = 2`, `e^{2πi/2^2}` lies in `ℚ(i)`. -/
theorem qftInexpr_phase_two_mem :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ 2) ∈ IntermediateField.adjoin ℚ {Complex.I} :=
  (exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff 2).mpr (by norm_num)
#print axioms qftInexpr_phase_two_mem

/-- At `k = 3`, `e^{2πi/2^3}` does not lie in `ℚ(i)`. -/
theorem qftInexpr_phase_three_not_mem :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ 3) ∉ IntermediateField.adjoin ℚ {Complex.I} :=
  mt (exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff 3).mp (by norm_num)
#print axioms qftInexpr_phase_three_not_mem

/-- `hadamard 0 0` does not lie in `ℚ(i)`. -/
theorem qftInexpr_hadamard_entry_not_mem :
    hadamard 0 0 ∉ IntermediateField.adjoin ℚ {Complex.I} := by
  intro hmem
  have he : Complex.exp (Real.pi / 4 * Complex.I)
      = ⟨1/2, 1/2⟩ / hadamard 0 0 := by
    rw [eq_div_iff_mul_eq hadamard_entry_ne_zero]
    exact omegaH_entry_zero
  have hmem_e : Complex.exp (Real.pi / 4 * Complex.I)
      ∈ IntermediateField.adjoin ℚ {Complex.I} := by
    rw [he]
    exact div_mem gauss_entry_mem hmem
  have hnot : Complex.exp (2 * Real.pi * Complex.I / 2 ^ 3)
      ∉ IntermediateField.adjoin ℚ {Complex.I} :=
    mt (exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff 3).mp (by norm_num)
  rw [exp_arg_three_eq] at hnot
  exact hnot hmem_e
#print axioms qftInexpr_hadamard_entry_not_mem

/-- At `n = 2`, `controlledR 2 0 1 2` is Atlas-implementable. -/
theorem qftInexpr_controlledR_two_impl :
    AtlasImplementable 2 (controlledR 2 0 1 2) := by
  have hct : (0:ℕ) ≠ 1 := by norm_num
  have hc : (0:ℕ) < 2 := by norm_num
  have ht : (1:ℕ) < 2 := by norm_num
  exact (atlasImplementable_controlledR_iff hct hc ht).mpr (le_refl 2)
#print axioms qftInexpr_controlledR_two_impl

/-- At `n = 2`, `controlledR 2 0 1 3` is not Atlas-implementable. -/
theorem qftInexpr_controlledR_three_not_impl :
    ¬ AtlasImplementable 2 (controlledR 2 0 1 3) := by
  have hct : (0:ℕ) ≠ 1 := by norm_num
  have hc : (0:ℕ) < 2 := by norm_num
  have ht : (1:ℕ) < 2 := by norm_num
  have hle : ¬ (3:ℕ) ≤ 2 := by norm_num
  exact mt (atlasImplementable_controlledR_iff hct hc ht).mp hle
#print axioms qftInexpr_controlledR_three_not_impl

private theorem controlledR_out_of_range_eq : controlledR 2 2 0 5 = 1 := by
  have hfun : (fun s : Fin (2 ^ 2) =>
        if qBit 2 s.val = 1 ∧ qBit 0 s.val = 1
        then Complex.exp (2 * Real.pi * Complex.I / 2 ^ 5) else 1) = fun _ => 1 := by
    funext s
    fin_cases s <;> simp [q20, q21, q22, q23]
  simp only [controlledR, controlledPhase, hfun]
  exact Matrix.diagonal_one

/-- At `n = 2`, `controlledR 2 2 0 5 = 1` (control qubit out of range). -/
theorem qftInexpr_controlledR_out_of_range : controlledR 2 2 0 5 = 1 :=
  controlledR_out_of_range_eq
#print axioms qftInexpr_controlledR_out_of_range

/-- At `n = 2`, `controlledR 2 2 0 5` is Atlas-implementable (empty list). -/
theorem qftInexpr_controlledR_out_of_range_impl :
    AtlasImplementable 2 (controlledR 2 2 0 5) := by
  rw [controlledR_out_of_range_eq]
  refine ⟨0, [], 1, ?_⟩
  simp only [ImplementsWithAncillas]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · intro φ
    simp only [applyCircuit, List.foldl_nil, Matrix.one_mulVec, one_smul]
#print axioms qftInexpr_controlledR_out_of_range_impl

/-- At `n = 1`, `controlledR 1 0 0 3` is not Atlas-implementable. -/
theorem qftInexpr_controlledR_self_not_impl :
    ¬ AtlasImplementable 1 (controlledR 1 0 0 3) := by
  have hc : (0:ℕ) < 1 := by norm_num
  have hk : (3:ℕ) ≤ 3 := by norm_num
  exact not_atlasImplementable_controlledR hc hc hk
#print axioms qftInexpr_controlledR_self_not_impl

/-- At `n = 3`, `qftMatrix (2^3)` is not Atlas-implementable. -/
theorem qftInexpr_qft_three_not_impl : ¬ AtlasImplementable 3 (qftMatrix (2 ^ 3)) := by
  have hn : (3:ℕ) ≤ 3 := by norm_num
  exact not_atlasImplementable_qftMatrix hn
#print axioms qftInexpr_qft_three_not_impl

/-- Every entry of `qftMatrix 4` lies in `ℚ(i)`. -/
theorem qftInexpr_qft_four_mem (j k : Fin 4) :
    qftMatrix 4 j k ∈ IntermediateField.adjoin ℚ {Complex.I} := by
  have hI : Complex.I ∈ IntermediateField.adjoin ℚ {Complex.I} :=
    IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton_iff.mpr rfl)
  have h2 : (2:ℂ) ∈ IntermediateField.adjoin ℚ {Complex.I} := by
    have h := IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {Complex.I}) (2:ℚ)
    have hcast : algebraMap ℚ ℂ (2:ℚ) = (2:ℂ) := by simp
    rwa [hcast] at h
  rw [qftMatrix_four]
  simp only [Matrix.of_apply]
  exact div_mem (pow_mem hI _) h2
#print axioms qftInexpr_qft_four_mem

/-- At `N = 2`, `gateMatrix 2 (embeddedGate omegaH 0 1)` is
`e^{iπ/4} • singleQubitGate 2 0 hadamard`. -/
theorem qftInexpr_omegaH_gate : gateMatrix 2 (embeddedGate omegaH 0 1)
    = Complex.exp (Real.pi / 4 * Complex.I) • singleQubitGate 2 0 hadamard := by
  have hpq : (0:ℕ) ≠ 1 := by norm_num
  have hp : (0:ℕ) < 2 := by norm_num
  have hq : (1:ℕ) < 2 := by norm_num
  exact gateMatrix_embeddedGate_omegaH hpq hp hq
#print axioms qftInexpr_omegaH_gate

/-- At `N = 2`, `gateMatrix 2 (embeddedGate omegaH 0 1) 1 1 = ⟨-1/2, -1/2⟩`. -/
theorem qftInexpr_omegaH_entry_one_one :
    gateMatrix 2 (embeddedGate omegaH 0 1) 1 1 = ⟨-1/2, -1/2⟩ := by
  have hpq : (0:ℕ) ≠ 1 := by norm_num
  have hp : (0:ℕ) < 2 := by norm_num
  have hq : (1:ℕ) < 2 := by norm_num
  rw [gateMatrix_embeddedGate_omegaH hpq hp hq, Matrix.smul_apply, smul_eq_mul]
  have hsq : singleQubitGate 2 0 hadamard 1 1 = hadamard 1 1 := by
    simp [singleQubitGate, Matrix.of_apply, q01]
  rw [hsq, hadamard_one_one, mul_neg, omegaH_entry_zero]
  apply Complex.ext <;> simp <;> norm_num
#print axioms qftInexpr_omegaH_entry_one_one

/-- At `N = 2`, `gateMatrix 2 (embeddedGate omegaH 0 1) 2 0 = 0`. -/
theorem qftInexpr_omegaH_entry_two_zero :
    gateMatrix 2 (embeddedGate omegaH 0 1) 2 0 = 0 := by
  have hpq : (0:ℕ) ≠ 1 := by norm_num
  have hp : (0:ℕ) < 2 := by norm_num
  have hq : (1:ℕ) < 2 := by norm_num
  rw [gateMatrix_embeddedGate_omegaH hpq hp hq, Matrix.smul_apply, smul_eq_mul]
  have hsq : singleQubitGate 2 0 hadamard 2 0 = 0 := by
    have hdis : ¬ ∀ k : Fin 2, k.val ≠ 0 →
        qBit k.val (2 : Fin (2 ^ 2)).val = qBit k.val (0 : Fin (2 ^ 2)).val := by
      decide
    simp only [singleQubitGate, Matrix.of_apply, hdis, ite_false]
  rw [hsq, mul_zero]
#print axioms qftInexpr_omegaH_entry_two_zero

/-- `[]` implements `1` on `n = 1` with `a = 2` clean ancillas, phase `1`. -/
theorem qftInexpr_nil_implements_one : ImplementsWithAncillas 1 2 [] 1 1 := by
  simp only [ImplementsWithAncillas]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · intro φ
    simp only [applyCircuit, List.foldl_nil, Matrix.one_mulVec, one_smul]
#print axioms qftInexpr_nil_implements_one

/-- At `n = 1, p = 0`, `[embeddedGate omegaH 0 1]` implements
`singleQubitGate 1 0 hadamard` up to `e^{iπ/4}` with one clean ancilla. -/
theorem qftInexpr_omegaH_one_ancilla : ImplementsWithAncillas 1 1 [embeddedGate omegaH 0 1]
    (Complex.exp (Real.pi / 4 * Complex.I)) (singleQubitGate 1 0 hadamard) := by
  have hp : (0:ℕ) < 1 := by norm_num
  exact implementsWithAncillas_embeddedGate_omegaH hp
#print axioms qftInexpr_omegaH_one_ancilla

/-- At `n = 1`, `[embeddedGate omegaH 0 1]` does not implement
`singleQubitGate 1 0 hadamard` with phase `1` and one clean ancilla. -/
theorem qftInexpr_omegaH_not_phase_one :
    ¬ ImplementsWithAncillas 1 1 [embeddedGate omegaH 0 1] 1
      (singleQubitGate 1 0 hadamard) := by
  intro h
  have hp : (0:ℕ) < 1 := by norm_num
  have htrue := implementsWithAncillas_embeddedGate_omegaH hp
  have hb1 := circuitAncillaBlock_eq_smul_of_implementsWithAncillas h
  have hb2 := circuitAncillaBlock_eq_smul_of_implementsWithAncillas htrue
  have hUU : (1:ℂ) • singleQubitGate 1 0 hadamard
      = Complex.exp (Real.pi / 4 * Complex.I) • singleQubitGate 1 0 hadamard := by
    rw [← hb1, ← hb2]
  have h00 := congrArg (fun M : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ => M 0 0) hUU
  simp only [Matrix.smul_apply, smul_eq_mul, one_mul] at h00
  have hentry : singleQubitGate 1 0 hadamard 0 0 = hadamard 0 0 := by
    simp [singleQubitGate, Matrix.of_apply, q00]
  have hUne : singleQubitGate 1 0 hadamard 0 0 ≠ 0 := by
    rw [hentry]
    exact hadamard_entry_ne_zero
  have he1 : Complex.exp (Real.pi / 4 * Complex.I) = 1 := by
    have h2 : singleQubitGate 1 0 hadamard 0 0 * 1
        = singleQubitGate 1 0 hadamard 0 0 * Complex.exp (Real.pi / 4 * Complex.I) := by
      rw [mul_one, mul_comm]
      exact h00
    exact (mul_left_cancel₀ hUne h2).symm
  have hmem : Complex.exp (Real.pi / 4 * Complex.I)
      ∈ IntermediateField.adjoin ℚ {Complex.I} := by
    rw [he1]
    exact one_mem _
  have hnot : Complex.exp (2 * Real.pi * Complex.I / 2 ^ 3)
      ∉ IntermediateField.adjoin ℚ {Complex.I} :=
    mt (exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff 3).mp (by norm_num)
  rw [exp_arg_three_eq] at hnot
  exact hnot hmem
#print axioms qftInexpr_omegaH_not_phase_one

/-- At `n = 1`, `[embeddedGate xGate 1 0]` does not implement `1` with one clean ancilla,
at any phase `z`. -/
theorem qftInexpr_xgate_not_impl_one (z : ℂ) :
    ¬ ImplementsWithAncillas 1 1 [embeddedGate xGate 1 0] z 1 := by
  intro h
  simp only [ImplementsWithAncillas] at h
  obtain ⟨-, -, hact⟩ := h
  have hspec := hact (Pi.single (0 : Fin (2 ^ 1)) 1)
  have hcongr := congrArg (fun f : Fin (2 ^ (1 + 1)) → ℂ => f 2) hspec
  have hqp : (1:ℕ) ≠ 0 := by norm_num
  have hqN : (1:ℕ) < 1 + 1 := by norm_num
  have hpN : (0:ℕ) < 1 + 1 := by norm_num
  have hflip : flipBit (1 + 1) 1 2 = 0 := by decide
  have hLHS : applyCircuit (1 + 1) [embeddedGate xGate 1 0]
      (tensorProd (Pi.single (0 : Fin (2 ^ 1)) 1) (zeroState 1)) 2 = 1 := by
    simp only [applyCircuit, List.foldl_cons, List.foldl_nil]
    rw [applyGate_embeddedGate_xGate hqp hqN hpN, hflip]
    simp [tensorProd, zeroState, Pi.single_eq_same]
  have hRHS : tensorProd (z • ((1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) *ᵥ
      Pi.single (0 : Fin (2 ^ 1)) 1)) (zeroState 1) 2 = 0 := by
    simp [tensorProd, zeroState]
  rw [hLHS, hRHS] at hcongr
  exact one_ne_zero hcongr
#print axioms qftInexpr_xgate_not_impl_one

/-- At `n = 2` with `a = 1`, no clean-ancilla block equals
`(1/2 : ℂ) • controlledR 2 0 1 3`. -/
theorem qftInexpr_block_ne_half (gs : List QGate) :
    circuitAncillaBlock 2 1 gs ≠ (1 / 2 : ℂ) • controlledR 2 0 1 3 := by
  have hc : (0:ℕ) < 2 := by norm_num
  have ht : (1:ℕ) < 2 := by norm_num
  have hk : (3:ℕ) ≤ 3 := by norm_num
  have hw : (1 / 2 : ℂ) ≠ 0 := by norm_num
  exact circuitAncillaBlock_ne_smul_controlledR hc ht hk 1 gs hw
#print axioms qftInexpr_block_ne_half

/-- At `N = 2`, `gateMatrix 2 (controlledGate zGate 0 1) 3 3 = -1`. -/
theorem qftInexpr_controlledZ_entry :
    gateMatrix 2 (controlledGate zGate 0 1) 3 3 = -1 := by
  have hct : (0:ℕ) ≠ 1 := by norm_num
  have hc : (0:ℕ) < 2 := by norm_num
  have ht : (1:ℕ) < 2 := by norm_num
  rw [gateMatrix_controlledGate_zGate hct hc ht]
  simp only [controlledR]
  rw [phase_one]
  simp [controlledPhase, q03, q13]
#print axioms qftInexpr_controlledZ_entry

/-- At `k = 0`, `e^{2πi/2^0}` lies in `ℚ(i)`. -/
theorem qftInexpr_phase_zero_mem :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ 0) ∈ IntermediateField.adjoin ℚ {Complex.I} := by
  rw [exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff]
  exact Nat.zero_le 2
#print axioms qftInexpr_phase_zero_mem

/-- At `n = 2`, `controlledR 2 0 1 0` is Atlas-implementable. -/
theorem qftInexpr_controlledR_zero_impl :
    AtlasImplementable 2 (controlledR 2 0 1 0) := by
  rw [atlasImplementable_controlledR_iff (by decide) (by decide) (by decide)]
  exact Nat.zero_le 2
#print axioms qftInexpr_controlledR_zero_impl

/-- At `N = 2`, `gateMatrix 2 (controlledGate sGate 0 1) 3 3 = Complex.I`. -/
theorem qftInexpr_controlledS_entry :
    gateMatrix 2 (controlledGate sGate 0 1) 3 3 = Complex.I := by
  rw [gateMatrix_controlledGate_sGate (by decide) (by decide) (by decide)]
  unfold controlledR controlledPhase
  rw [Matrix.diagonal_apply_eq]
  have h3 : (3 : Fin (2 ^ 2)).val = 3 := by decide
  have hc : qBit 0 (3 : Fin (2 ^ 2)).val = 1 ∧ qBit 1 (3 : Fin (2 ^ 2)).val = 1 := by
    rw [h3, q03, q13]
    exact ⟨rfl, rfl⟩
  simp only [hc]
  have hexp : (2 : ℂ) * Real.pi * Complex.I / 2 ^ 2 = Real.pi / 2 * Complex.I := by
    field_simp
  rw [hexp]
  exact Complex.exp_pi_div_two_mul_I
#print axioms qftInexpr_controlledS_entry

/-- At `n = 1` with one ancilla, `X` on the high-order ancilla has zero clean-ancilla block. -/
theorem qftInexpr_block_xgate_on_ancilla :
    circuitAncillaBlock 1 1 [embeddedGate xGate 1 0] = 0 := by
  ext i j
  unfold circuitAncillaBlock MathlibExt.Quantum.BlockEncoding.ancillaBlock
  simp
  have hwell : ∀ g ∈ [embeddedGate xGate 1 0], QGateWellFormed 2 g := by
    intro g hg
    simp at hg
    rw [hg]
    exact embeddedGate_wellFormed xGate xGate_unitary (by decide) (by decide)
      (by decide)
  have happ : applyCircuit 2 [embeddedGate xGate 1 0]
      (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) 1) =
      ((circuitMatrix 2 [embeddedGate xGate 1 0]).mulVec
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) 1)) :=
    applyCircuit_eq_circuitMatrix_mulVec hwell _
  have hcirc : ((circuitMatrix 2 [embeddedGate xGate 1 0]).mulVec
      (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) 1)) =
      Pi.single (flipBit 2 1
        ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j))) 1 := by
    rw [← happ]
    have hfold : applyCircuit 2 [embeddedGate xGate 1 0]
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) 1) =
        applyGate 2 (embeddedGate xGate 1 0)
          (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) 1) := by
      unfold applyCircuit
      simp
    rw [hfold]
    exact applyGate_embeddedGate_xGate_single (by decide) (by decide) (by decide)
      _
  have hne : (MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, i) ≠
      flipBit 2 1 ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) := by
    fin_cases i <;> fin_cases j <;> decide
  have hmul : (((circuitMatrix 2 [embeddedGate xGate 1 0]).mulVec
      (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) 1))
      ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, i))) = 0 := by
    rw [hcirc]
    exact Pi.single_eq_of_ne hne 1
  have hcol : (((circuitMatrix 2 [embeddedGate xGate 1 0]).mulVec
      (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) 1))
      ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, i))) =
      (circuitMatrix 2 [embeddedGate xGate 1 0])
        ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, i))
        ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 1 1) (0, j)) := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hcol]
  exact hmul
#print axioms qftInexpr_block_xgate_on_ancilla

/-- At `n = 1`, `X` on the high-order ancilla does not implement `X` on the data qubit, at
any phase `z`. -/
theorem qftInexpr_xgate_on_ancilla_not_impl_x (z : ℂ) :
    ¬ ImplementsWithAncillas 1 1 [embeddedGate xGate 1 0] z
      (singleQubitGate 1 0 (complexOfGRatMatrix xGate)) := by
  intro h
  have hact := h.2.2
  have heq := hact (Pi.single (0 : Fin (2 ^ 1)) 1)
  have hcongr := congrFun heq (2 : Fin (2 ^ (1 + 1)))
  have hfold : applyCircuit (1 + 1) [embeddedGate xGate 1 0]
      (tensorProd (Pi.single (0 : Fin (2 ^ 1)) 1) (zeroState 1)) =
      applyGate (1 + 1) (embeddedGate xGate 1 0)
        (tensorProd (Pi.single (0 : Fin (2 ^ 1)) 1) (zeroState 1)) := by
    unfold applyCircuit
    simp
  have hleft : applyCircuit (1 + 1) [embeddedGate xGate 1 0]
      (tensorProd (Pi.single (0 : Fin (2 ^ 1)) 1) (zeroState 1))
      (2 : Fin (2 ^ (1 + 1))) = 1 := by
    rw [hfold]
    rw [applyGate_embeddedGate_xGate (by decide) (by decide) (by decide)]
    have hflip : flipBit (1 + 1) 1 (2 : Fin (2 ^ (1 + 1))) =
        (0 : Fin (2 ^ (1 + 1))) := by decide
    rw [hflip]
    unfold tensorProd zeroState
    simp
  have hright : tensorProd
      (z • ((singleQubitGate 1 0 (complexOfGRatMatrix xGate)) *ᵥ
        (Pi.single (0 : Fin (2 ^ 1)) 1))) (zeroState 1)
      (2 : Fin (2 ^ (1 + 1))) = 0 := by
    unfold tensorProd zeroState
    simp
  rw [hleft, hright] at hcongr
  exact one_ne_zero hcongr
#print axioms qftInexpr_xgate_on_ancilla_not_impl_x

/-- At `n = 2` with no ancillas, the block of `X` on qubit `0` followed by a CNOT from `0` to
`1` has `(3, 0)` entry `1` and `(0, 3)` entry `0`. -/
theorem qftInexpr_block_asymmetric :
    circuitAncillaBlock 2 0 [embeddedGate xGate 0 1, controlledGate xGate 0 1] 3 0 = 1 ∧
      circuitAncillaBlock 2 0 [embeddedGate xGate 0 1, controlledGate xGate 0 1] 0 3 = 0 := by
  have hwell : ∀ g ∈ [embeddedGate xGate 0 1, controlledGate xGate 0 1],
      QGateWellFormed 2 g := by
    intro g hg
    simp at hg
    rcases hg with rfl | rfl
    · exact embeddedGate_wellFormed xGate xGate_unitary (by decide) (by decide)
        (by decide)
    · exact controlledGate_wellFormed xGate xGate_unitary (by decide) (by decide)
        (by decide)
  constructor
  · unfold circuitAncillaBlock MathlibExt.Quantum.BlockEncoding.ancillaBlock
    simp
    have happ : applyCircuit 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1]
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) 1) =
        ((circuitMatrix 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1]).mulVec
          (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) 1)) :=
      applyCircuit_eq_circuitMatrix_mulVec hwell _
    have hcirc : ((circuitMatrix 2 [embeddedGate xGate 0 1,
        controlledGate xGate 0 1]).mulVec
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) 1)) =
        Pi.single (cnotIndex 2 0 1
          (flipBit 2 0 ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)))) 1 := by
      rw [← happ]
      have hfold : applyCircuit 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1]
          (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) 1) =
          applyGate 2 (controlledGate xGate 0 1)
            (applyGate 2 (embeddedGate xGate 0 1)
              (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) 1)) := by
        unfold applyCircuit
        simp
      rw [hfold]
      rw [applyGate_embeddedGate_xGate_single (by decide) (by decide) (by decide) _]
      rw [applyGate_cnot_single (by decide) (by decide) (by decide) _]
    have heq : (MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3) = cnotIndex 2 0 1
        (flipBit 2 0 ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0))) := by decide
    have hmul : (((circuitMatrix 2 [embeddedGate xGate 0 1,
        controlledGate xGate 0 1]).mulVec
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) 1))
        ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3))) = 1 := by
      rw [hcirc, heq, Pi.single_eq_same]
    have hcol : (((circuitMatrix 2 [embeddedGate xGate 0 1,
        controlledGate xGate 0 1]).mulVec
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) 1))
        ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3))) =
        (circuitMatrix 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1])
          ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3))
          ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0)) := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [← hcol]
    exact hmul
  · unfold circuitAncillaBlock MathlibExt.Quantum.BlockEncoding.ancillaBlock
    simp
    have happ : applyCircuit 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1]
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) 1) =
        ((circuitMatrix 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1]).mulVec
          (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) 1)) :=
      applyCircuit_eq_circuitMatrix_mulVec hwell _
    have hcirc : ((circuitMatrix 2 [embeddedGate xGate 0 1,
        controlledGate xGate 0 1]).mulVec
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) 1)) =
        Pi.single (cnotIndex 2 0 1
          (flipBit 2 0 ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)))) 1 := by
      rw [← happ]
      have hfold : applyCircuit 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1]
          (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) 1) =
          applyGate 2 (controlledGate xGate 0 1)
            (applyGate 2 (embeddedGate xGate 0 1)
              (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) 1)) := by
        unfold applyCircuit
        simp
      rw [hfold]
      rw [applyGate_embeddedGate_xGate_single (by decide) (by decide) (by decide) _]
      rw [applyGate_cnot_single (by decide) (by decide) (by decide) _]
    have hne : (MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0) ≠ cnotIndex 2 0 1
        (flipBit 2 0 ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3))) := by decide
    have hmul : (((circuitMatrix 2 [embeddedGate xGate 0 1,
        controlledGate xGate 0 1]).mulVec
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) 1))
        ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0))) = 0 := by
      rw [hcirc]
      exact Pi.single_eq_of_ne hne 1
    have hcol : (((circuitMatrix 2 [embeddedGate xGate 0 1,
        controlledGate xGate 0 1]).mulVec
        (Pi.single ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) 1))
        ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0))) =
        (circuitMatrix 2 [embeddedGate xGate 0 1, controlledGate xGate 0 1])
          ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 0))
          ((MathlibExt.Quantum.BlockEncoding.qubitAncillaEquiv 2 0) (0, 3)) := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [← hcol]
    exact hmul
#print axioms qftInexpr_block_asymmetric

end Cslib.Complexity.Classes.Tests
