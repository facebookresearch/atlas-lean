/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.PauliTwirl

/-!
# Consequences of the one-qubit Pauli twirl

## Main results

- `PhyslibExtTest.QuantumInfo.PauliTwirl.one_qubit_probability_bounds` bounds every
  one-qubit Pauli weight between zero and one.
- `PhyslibExtTest.QuantumInfo.PauliTwirl.one_qubit_kraus_independent_mixture` shows that
  two finite Kraus representations of the same one-qubit channel give the same Pauli mixture
  on every complex matrix.
-/

@[expose] public section

open MathlibExt.Quantum.PauliExpansion
open PhyslibExt.QuantumInformation

namespace PhyslibExtTest.QuantumInfo.PauliTwirl

/-- `PhyslibExtTest.QuantumInfo.PauliTwirl.one_qubit_probability_bounds` uses positivity
and normalization to bound every Pauli weight of a one-qubit channel. -/
theorem one_qubit_probability_bounds {r : Type*} [Fintype r]
    (Λ : CPTPMap (Fin 1 → ZMod 2) (Fin 1 → ZMod 2))
    (A : r → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ)
    (hΛ : Λ.map = CompletelyPositiveMap.krausLinearMap A)
    (a b : Fin 1 → ZMod 2) :
    0 ≤ ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 ∧
      ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 ≤ 1 := by
  classical
  have h := pauliTwirl_eq_pauliChannel Λ A hΛ
  refine ⟨h.2.1 a b, ?_⟩
  have hb : (∑ l, ‖pauliCoeff (A l) a b‖ ^ 2) ≤
      ∑ b', ∑ l, ‖pauliCoeff (A l) a b'‖ ^ 2 :=
    Finset.single_le_sum (fun b' _ => h.2.1 a b') (Finset.mem_univ b)
  have ha : (∑ b', ∑ l, ‖pauliCoeff (A l) a b'‖ ^ 2) ≤
      ∑ a', ∑ b', ∑ l, ‖pauliCoeff (A l) a' b'‖ ^ 2 :=
    Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => h.2.1 a' b')
      (Finset.mem_univ a)
  exact (hb.trans ha).trans_eq h.2.2

/-- `PhyslibExtTest.QuantumInfo.PauliTwirl.one_qubit_kraus_independent_mixture` uses the
all-matrix equality to remove the choice of finite Kraus representation from the Pauli mixture. -/
theorem one_qubit_kraus_independent_mixture {r s : Type*} [Fintype r] [Fintype s]
    (Λ : CPTPMap (Fin 1 → ZMod 2) (Fin 1 → ZMod 2))
    (A : r → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ)
    (B : s → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ)
    (hA : Λ.map = CompletelyPositiveMap.krausLinearMap A)
    (hB : Λ.map = CompletelyPositiveMap.krausLinearMap B)
    (ρ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) :
    (∑ a, ∑ b, ((∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 : ℝ) : ℂ) •
      (hermPauli a b * ρ * hermPauli a b)) =
    ∑ a, ∑ b, ((∑ l, ‖pauliCoeff (B l) a b‖ ^ 2 : ℝ) : ℂ) •
      (hermPauli a b * ρ * hermPauli a b) := by
  exact ((pauliTwirl_eq_pauliChannel Λ A hA).1 ρ).symm.trans
    ((pauliTwirl_eq_pauliChannel Λ B hB).1 ρ)

end PhyslibExtTest.QuantumInfo.PauliTwirl
