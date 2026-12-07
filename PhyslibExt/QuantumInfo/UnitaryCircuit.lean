/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.CircuitBridge
public import CSLibExt.Computability.Complexity.QuantumGates.UnitaryCircuit
import CSLibExt.Computability.Complexity.QuantumGates.QFTInexpressibility

/-!
# Channels of finite unitary circuits

## i. Overview

An exact circuit unitary induces Physlib's unitary channel `CPTPMap.ofUnitary`. Multiplying the
entire unitary by a scalar of norm one does not change the channel. This statement concerns the
channel of an already assembled circuit, not substitution beneath a coherent control.

## ii. Key results

* `channel_eq_of_phaseEquivalent`: a unit global phase cancels in unitary conjugation.
* `ofUnitary_encodedHadamard`: the Gaussian-rational `omegaH` gate induces the same unitary
  channel as the mathematical Hadamard `hadamardOn`.
* `circuitChannel_eq_ofLegacy`: agreement with the legacy `circuitChannel` on register pairs.

## iii. Table of contents

* Unitary channels and the legacy bridge.

## iv. References

M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Chapters 2 and 4.
-/

@[expose] public section

namespace PhyslibExt.QuantumInfo.CircuitBridge

set_option autoImplicit false

open Cslib.Complexity.Classes
open scoped Matrix

/-- Two circuits that are `PhaseEquivalent` induce the same unitary channel on all density
operators. -/
lemma channel_eq_of_phaseEquivalent {n : ℕ} {C D : UnitaryCircuit n}
    (h : C.PhaseEquivalent D) : CPTPMap.ofUnitary C.eval = CPTPMap.ofUnitary D.eval := by
  obtain ⟨z, hz, he⟩ := h
  have hunit : z * star z = 1 := by rw [Complex.star_def, RCLike.mul_conj, hz]; norm_num
  apply CPTPMap.ext
  apply LinearMap.ext
  intro A
  change C.matrix * A * C.matrixᴴ = D.matrix * A * D.matrixᴴ
  rw [he, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hunit, one_smul]

/-- For distinct wires `p, q < n`, the legacy Gaussian-rational `embeddedGate omegaH p q` induces
the same unitary channel as `hadamardOn p`, even though its exact matrix carries an extra global
phase `exp (πi/4)`. -/
lemma ofUnitary_encodedHadamard {n p q : ℕ} (hne : p ≠ q) (hp : p < n) (hq : q < n) :
    CPTPMap.ofUnitary (UnitaryCircuit.ofLegacy [QuantumGates.embeddedGate QuantumGates.omegaH p q]
      (fun g hg => by
        obtain rfl := List.mem_singleton.mp hg
        exact QuantumGates.embeddedGate_wellFormed _ QuantumGates.omegaH_unitary hne hp hq)).eval =
    CPTPMap.ofUnitary (UnitaryCircuit.hadamardOn p hp).eval := by
  apply channel_eq_of_phaseEquivalent
  refine ⟨Complex.exp (Real.pi / 4 * Complex.I), ?_, ?_⟩
  · simpa using Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
  · rw [UnitaryCircuit.matrix_ofLegacy, UnitaryCircuit.hadamardOn, UnitaryCircuit.matrix_ofGate]
    simpa only [circuitMatrix, List.foldl_cons, List.foldl_nil, mul_one] using
      QuantumGates.gateMatrix_embeddedGate_omegaH hne hp hq

/-- For every well-formed legacy gate list on `v + m` qubits, `circuitChannel v m gs` agrees with
conjugating `CPTPMap.ofUnitary (UnitaryCircuit.ofLegacy gs h).eval` by `qubitSplit v m`. -/
lemma circuitChannel_eq_ofLegacy {v m : ℕ} (gs : List QGate)
    (h : ∀ g ∈ gs, QGateWellFormed (v + m) g) : circuitChannel v m gs =
      CPTPMap.ofEquiv (qubitSplit v m).symm ∘ₘ
        CPTPMap.ofUnitary (UnitaryCircuit.ofLegacy gs h).eval ∘ₘ
          CPTPMap.ofEquiv (qubitSplit v m) := by
  have hu : circuitUnitary (v + m) gs = (UnitaryCircuit.ofLegacy gs h).eval := by
    apply Subtype.ext
    rw [circuitUnitary, dite_eq_left h]
    exact (UnitaryCircuit.matrix_ofLegacy gs h).symm
  rw [circuitChannel, hu]

end PhyslibExt.QuantumInfo.CircuitBridge
