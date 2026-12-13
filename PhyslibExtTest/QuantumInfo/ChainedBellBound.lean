/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ChainedBellBound
import Mathlib.Tactic.NormNum

noncomputable section

open ChainedBell Real Matrix
open scoped Matrix Kronecker

namespace ChainedBellExamples

-- Three settings per side: reversing Bob's signs gives the negative classical extremum.
-- The absolute classical maximum is four, not the algebraic bound six.
example : let p : PMF ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
      PMF.pure (fun _ ↦ false, fun _ ↦ true)
    chainScore (classicalCorrelation p) = -4 ∧
      IsGreatest {r : ℝ | ∃ q : PMF ((Fin 3 → Bool) × (Fin 3 → Bool)),
        r = |chainScore (classicalCorrelation q)|} 4 := by
  intro p
  refine ⟨?_, by convert classical_maximum (n := 3) using 1; norm_num⟩
  have hc (i j : Fin 3) : classicalCorrelation p i j = -1 := by
    simp only [p, classicalCorrelation, PMF.pure_apply, apply_ite ENNReal.toReal,
      ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]; norm_num
  norm_num [chainScore, Fin.sum_univ_three, hc]

-- Two settings give the CHSH value; three settings give a different sharp score on the same
-- Bell pair. These are evaluations of the physical experiment, not just abstract upper bounds.
example : let δ := π / 4
    let A := fun i : Fin 2 ↦ qubitObservable (2 * i.val * δ)
    let B := fun j : Fin 2 ↦ qubitObservable ((2 * j.val + 1) * δ)
    chainScore (quantumCorrelation (MState.pure (Ket.MES (Fin 2))) A B) = 2 * √2 := by
  have h := qubit_attainment (n := 2)
  norm_num [Real.cos_pi_div_four] at h
  dsimp only; rw [h]; ring

example : let δ := π / 6
    let A := fun i : Fin 3 ↦ qubitObservable (2 * i.val * δ)
    let B := fun j : Fin 3 ↦ qubitObservable ((2 * j.val + 1) * δ)
    let T := quantumCorrelation (MState.pure (Ket.MES (Fin 2))) A B
    chainScore T = 3 * √3 ∧ T 0 2 = -(√3 / 2) := by
  dsimp only; constructor
  · convert qubit_attainment (n := 3) using 1 <;> norm_num [Real.cos_pi_div_six]; ring
  · rw [quantumCorrelation, (bell_pair_correlation _ _).2.2]
    norm_num; rw [show 5 * (π / 6) = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]

-- A fully mixed source is distinct from a Bell pair: traceless Pauli measurements give zero
-- product correlation on the mixed source, but identical coplanar axes give one on the pair.
example : let A := fun _ : Fin 2 ↦ qubitObservable 0
    quantumCorrelation (MState.uniform : MState (Fin 2 × Fin 2)) A A 0 0 = 0 ∧
    quantumCorrelation (MState.pure (Ket.MES (Fin 2))) A A 0 0 = 1 := by
  dsimp only; constructor
  · simp [quantumCorrelation, qubitObservable, MState.uniform, MState.m, PauliMatrix.pauliMatrix,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  · simpa [quantumCorrelation] using (bell_pair_correlation 0 0).2.2

-- The real Hilbert–Schmidt argument does not assume real matrix entries. On Φ⁺ the Y⊗Y
-- correlation has the opposite sign from the X⊗X and Z⊗Z correlations.
open scoped PauliMatrix in
example : quantumCorrelation (MState.pure (Ket.MES (Fin 2)))
      (fun _ : Fin 2 ↦ σ2) (fun _ : Fin 2 ↦ σ2) 0 0 = -1 := by
  norm_num [quantumCorrelation, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, MState.pure_apply, Ket.apply, Ket.MES, PauliMatrix.pauliMatrix,
    Complex.mul_re, Complex.mul_im, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

end ChainedBellExamples
