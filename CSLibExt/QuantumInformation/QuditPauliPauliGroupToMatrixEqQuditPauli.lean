/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.QuantumInformation.QuditPauli
public import CSLibExt.Coding.PauliGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Tactic.Ring

/-!
# Qubit Pauli operators as qudit Pauli operators

For `F = ZMod 2`, the tensor product of qudit shift and clock operators agrees with the
binary Pauli matrix, with the same fourth-root phase.

## Main results

* `MathlibExt.QuantumInformation.QuditPauliWanted.pauliGroup_toMatrix_eq_quditPauli`
  identifies the matrix of a Pauli group element with its phased qudit operator.

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
  Section II, the definitions of `X(a)` and `Z(b)`.
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.QuantumInformation.QuditPauliWanted

open Cslib.CodingTheory MathlibExt.QuantumInformation.QuditPauli

private theorem omega_two : omega 2 = -1 := by
  have h : (2 * Real.pi * Complex.I / (2 : ℂ)) = (Real.pi : ℂ) * Complex.I := by ring
  rw [omega, Nat.cast_ofNat, h, Complex.exp_pi_mul_I]

private theorem qubit_factor (a b u v : ZMod 2) :
    (quditX a * quditZ 2 b) u v = if u = v + a then CSS.sign (b * v) else 0 := by
  simp [quditZ, Matrix.mul_diagonal, quditX, omega_two,
    CSS.sign, ite_mul]

/-- **Qubit Pauli operators as qudit Pauli operators.** For `q = 2` the qudit operators
`X(x) Z(z)` (`quditPauli 2`) are the qubit Pauli operators up to phase: every element
`i ^ k X^x Z^z` of the Pauli group `Cslib.CodingTheory.PauliGroup n` has matrix `i ^ k` times
`X(x) Z(z)`.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
Section II, the definitions of `X(a)` and `Z(b)`. -/
public theorem pauliGroup_toMatrix_eq_quditPauli (n : ℕ) (P : PauliGroup n) :
    P.toMatrix = Complex.I ^ P.phase.val • quditPauli 2 P.x P.z := by
  classical
  unfold PauliGroup.toMatrix
  congr 1
  ext u v
  simp only [CSS.pauli, quditPauli, Matrix.of_apply, qubit_factor]
  rw [Finset.prod_ite_zero]
  have hshift : (∀ i ∈ (Finset.univ : Finset (Fin n)), u i = v i + P.x i) ↔
      u = v + P.x := by
    simp only [Finset.mem_univ, forall_true_left, funext_iff, Pi.add_apply]
  let χ : ZMod 2 →+ Additive ℂ :=
    { toFun := CSS.sign
      map_zero' := CSS.sign_zero
      map_add' := CSS.sign_add }
  have hsign : CSS.sign (P.z ⬝ᵥ v) = ∏ i, CSS.sign (P.z i * v i) :=
    map_sum χ (fun i => P.z i * v i) Finset.univ
  simp only [hshift, hsign]

end MathlibExt.QuantumInformation.QuditPauliWanted
