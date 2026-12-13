/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QuantumFingerprintSwapTest
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open QuantumFingerprint Complex Matrix Finset Braket

namespace FingerprintExamples

-- The rejected ancilla row is antisymmetric, including the minus sign after the second H.
example : let out := swapTestOutput (Ket.basis (0 : Qubit)) (Ket.basis 1)
    out (1, (0, 1)) = 1/2 ∧ out (1, (1, 0)) = -1/2 := by
  obtain ⟨_, _, h, _⟩ := swap_test (Ket.basis (0 : Qubit)) (Ket.basis 1)
  constructor <;> rw [h] <;> norm_num [Ket.basis, Ket.apply]

/-- Equatorial qubit with relative phase $z$. -/
private def phaseKet (z : ℂ) (hz : ‖z‖ = 1) : Ket Qubit where
  vec a := ((Real.sqrt 2 : ℂ)⁻¹) * (if a = 0 then 1 else z)
  normalized' := by norm_num [Fin.sum_univ_two, hz, inv_pow, Real.sq_sqrt]

-- The overlap between |+⟩ and |+i⟩ is non-real; using its real part squared would give 5/8.
example : let φ := phaseKet 1 (by simp)
    let ψ := phaseKet I (by simp)
    Braket.dot (φ : Bra Qubit) ψ = (1 + I)/2 ∧ acceptance φ ψ = 3/4 := by
  intro φ ψ
  have sqc : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h : Braket.dot (φ : Bra Qubit) ψ = (1 + I)/2 := by
    change (∑ a : Qubit, star (φ a) * ψ a) = _
    norm_num [φ, ψ, phaseKet, Ket.apply, Fin.sum_univ_two, Complex.star_def, ← mul_assoc, sqc]
    ring
  refine ⟨h, ?_⟩; rw [(swap_test φ ψ).2.2.2, h]; norm_num [Complex.normSq_apply]

-- Length three does not require a power-of-two code. With one differing bit, the overlap
-- is 2/3 and the two-test false-acceptance probability is (13/18)², not (2/3)².
example : let x : Fin 3 → Qubit := ![0, 0, 1]
    let y : Fin 3 → Qubit := ![0, 1, 1]
    Braket.dot ((fingerprint x) : Bra _) (fingerprint y) = 2/3 ∧
    parallelAcceptance 2 (fingerprint x) (fingerprint y) = 169/324 ∧
    parallelAcceptance 0 (fingerprint x) (fingerprint y) = 1 := by
  intro x y
  have hd : hammingDist x y = 1 := by decide
  obtain ⟨ha, _, _⟩ := fingerprint_overlap x y
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hd]; norm_num
  · rw [(independent_tests 2 _ _).2, ha, hd]; norm_num [Complex.normSq_ofReal]
  · rw [(independent_tests 0 _ _).1, pow_zero]

end FingerprintExamples
